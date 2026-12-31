//! Pattern usefulness and exhaustiveness analysis (Maranget's algorithm).
//!
//! The arms of a `match` form a matrix with one row per unguarded arm. An arm
//! is unreachable when it is not *useful* against the rows above it, and the
//! match is non-exhaustive when a row of wildcards would still be useful
//! against all of them; the witness is the value that row stands for. The
//! analysis recurses into constructor payloads, so a pattern nested at any
//! depth (`Err(E::B(_))`) is split the same way as the outermost one.
//!
//! What a type looks like -- its constructors and the types of their fields --
//! is for the caller to say through [`Signature`]; this crate knows no type
//! checker.

use paco_syntax::ast::{Literal, MatchArm, Pat};

/// What the analysis needs to know about the types a `match` is over.
pub trait Signature {
    /// A handle for a type, cheap to clone.
    type Ty: Clone;

    /// The shape of `ty`.
    fn shape(&self, ty: &Self::Ty) -> Shape<Self::Ty>;
}

/// How the values of a type are told apart.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Shape<T> {
    /// Every value is built by exactly one of these constructors, listed in
    /// declaration order.
    Closed(Vec<Constructor<T>>),
    /// The integers from `min` to `max`, told apart by literals and ranges.
    Ints { min: i128, max: i128 },
    /// Every character, told apart like integers, by code point.
    Chars,
    /// Values are told apart by literals alone (strings, floats), so no finite
    /// set of arms covers them all.
    Open,
    /// Not analysed: a refutable pattern of this type covers nothing and is
    /// never reported.
    Unknown,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Constructor<T> {
    /// What a diagnostic calls it (`Shape::Circle`, `true`); empty for the one
    /// constructor of a tuple.
    pub name: String,
    /// The types of its fields, in order.
    pub fields: Vec<T>,
    /// Their names, in the same order; empty when they have none.
    pub names: Vec<String>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UsefulnessReport {
    pub unreachable_arms: Vec<UnreachableArm>,
    pub missing_witness: Option<String>,
    /// Patterns that together match what no arm does, in declaration order,
    /// when there is something missing.
    pub missing: Vec<String>,
}

/// More patterns than this say less than a `_`.
const MAX_MISSING: usize = 32;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnreachableArm {
    pub index: usize,
    pub witness: Option<String>,
}

pub fn analyze_match<S: Signature>(arms: &[MatchArm], scrutinee: &S::Ty, signature: &S) -> UsefulnessReport {
    let check = Check { signature };
    let types = [scrutinee.clone()];
    let mut rows: Vec<Row> = Vec::new();
    let mut unreachable_arms = Vec::new();

    for (index, arm) in arms.iter().enumerate() {
        let lowered = lower(&arm.pattern, scrutinee, signature);
        let reachable = match &lowered {
            Some(pattern) => check.useful(&rows, std::slice::from_ref(pattern), &types),
            // A pattern the analysis cannot read is only known to be dead once
            // the arms above leave nothing to match.
            None => check.missing(&rows, &types).is_some(),
        };
        if !reachable {
            let witness = check.already_covered(&rows, lowered.as_ref(), &types);
            unreachable_arms.push(UnreachableArm { index, witness: Some(witness) });
            continue;
        }
        if let (Some(pattern), None) = (lowered, &arm.guard) {
            rows.push(vec![pattern]);
        }
    }

    let mut missing = Vec::new();
    while let Some(witness) = check.missing(&rows, &types) {
        if missing.len() == MAX_MISSING {
            missing.truncate(1);
            return UsefulnessReport { unreachable_arms, missing_witness: missing.pop(), missing: vec!["_".into()] };
        }
        missing.extend(witness.first().map(render));
        rows.push(witness);
    }
    UsefulnessReport { unreachable_arms, missing_witness: missing.first().cloned(), missing }
}

/// A value of type `ty` that `pattern` does not match, or `None` when it
/// matches all of them.
pub fn missed_by<S: Signature>(pattern: &Pat, ty: &S::Ty, signature: &S) -> Option<String> {
    let rows: Vec<Row> = lower(pattern, ty, signature).map(|pattern| vec![pattern]).into_iter().collect();
    Check { signature }.missing(&rows, std::slice::from_ref(ty)).and_then(|witness| witness.first().map(render))
}

impl<T> Shape<T> {
    /// The positions of its values, for a type whose values have an order.
    fn positions(&self) -> Vec<(i128, i128)> {
        match self {
            Shape::Ints { min, max } => vec![(*min, *max)],
            // The surrogates between the two are not characters.
            Shape::Chars => vec![(0, 0xD7FF), (0xE000, 0x10_FFFF)],
            _ => Vec::new(),
        }
    }

    /// The value at `position`, one of `positions`.
    fn scalar_at(&self, position: i128) -> Scalar {
        match (self, u32::try_from(position).ok().and_then(char::from_u32)) {
            (Shape::Chars, Some(value)) => Scalar::Char(value),
            _ => Scalar::Int(position),
        }
    }
}

impl<T> Constructor<T> {
    fn applied_to(&self, fields: Vec<Pt>) -> Pt {
        Pt::Con { name: self.name.clone(), fields, names: self.names.clone() }
    }
}

/// A pattern lowered against the type it is matched with.
#[derive(Clone, Debug)]
enum Pt {
    Wild,
    /// A constructor of a closed type: a variant, `true`/`false`, a tuple.
    Con {
        name: String,
        fields: Vec<Pt>,
        /// The fields' names, empty when they have none.
        names: Vec<String>,
    },
    /// A literal of an open type that has no ranges, by its key.
    Value(String),
    /// Integers or characters; a literal is a range of one.
    Range(ScalarRange),
    Or(Vec<Pt>),
}

type Row = Vec<Pt>;

struct Check<'a, S> {
    signature: &'a S,
}

impl<S: Signature> Check<'_, S> {
    /// Whether some value matches `pattern` (one pattern per column of `types`)
    /// that no row matches.
    fn useful(&self, rows: &[Row], pattern: &[Pt], types: &[S::Ty]) -> bool {
        let (Some((head, pattern_rest)), Some((ty, types_rest))) = (pattern.split_first(), types.split_first()) else {
            return rows.is_empty();
        };
        let rows = expand_or(rows);
        match head {
            Pt::Or(alternatives) => alternatives.iter().any(|alternative| {
                let pattern = [std::slice::from_ref(alternative), pattern_rest].concat();
                self.useful(&rows, &pattern, types)
            }),
            Pt::Con { name, fields, .. } => {
                let Shape::Closed(constructors) = self.signature.shape(ty) else {
                    return true;
                };
                let Some(constructor) = constructors.iter().find(|constructor| constructor.name == *name) else {
                    return true;
                };
                self.useful(
                    &specialize(&rows, name, constructor.fields.len()),
                    &[fields.as_slice(), pattern_rest].concat(),
                    &[constructor.fields.as_slice(), types_rest].concat(),
                )
            }
            Pt::Value(_) => {
                let rows: Vec<Row> =
                    rows.iter().filter(|row| covers(&row[0], head)).map(|row| row[1..].to_vec()).collect();
                self.useful(&rows, pattern_rest, types_rest)
            }
            Pt::Range(range) => {
                let within: Vec<_> =
                    self.signature.shape(ty).positions().into_iter().filter_map(|part| range.clip(part)).collect();
                // A range that holds no value of the type has its own error.
                within.is_empty()
                    || split(&rows, &within)
                        .into_iter()
                        .any(|part| self.useful(&rows_over(&rows, part), pattern_rest, types_rest))
            }
            Pt::Wild => match self.signature.shape(ty) {
                Shape::Closed(constructors)
                    if constructors.iter().all(|constructor| is_present(&rows, constructor)) =>
                {
                    constructors.iter().any(|constructor| {
                        let arity = constructor.fields.len();
                        self.useful(
                            &specialize(&rows, &constructor.name, arity),
                            &[vec![Pt::Wild; arity].as_slice(), pattern_rest].concat(),
                            &[constructor.fields.as_slice(), types_rest].concat(),
                        )
                    })
                }
                shape @ (Shape::Ints { .. } | Shape::Chars) => split(&rows, &shape.positions())
                    .into_iter()
                    .any(|part| self.useful(&rows_over(&rows, part), pattern_rest, types_rest)),
                _ => self.useful(&default_rows(&rows), pattern_rest, types_rest),
            },
        }
    }

    /// A value, one pattern per column of `types`, that no row matches.
    fn missing(&self, rows: &[Row], types: &[S::Ty]) -> Option<Vec<Pt>> {
        let Some((ty, types_rest)) = types.split_first() else {
            return rows.is_empty().then(Vec::new);
        };
        let rows = expand_or(rows);
        let constructors = match self.signature.shape(ty) {
            Shape::Closed(constructors) => constructors,
            shape @ (Shape::Ints { .. } | Shape::Chars) => {
                return split(&rows, &shape.positions()).into_iter().find_map(|part| {
                    let rest = self.missing(&rows_over(&rows, part), types_rest)?;
                    Some([vec![part_pattern(&shape, part)], rest].concat())
                });
            }
            _ => return self.missing(&default_rows(&rows), types_rest).map(|rest| [vec![Pt::Wild], rest].concat()),
        };
        for constructor in &constructors {
            let arity = constructor.fields.len();
            let witness = if is_present(&rows, constructor) {
                let specialized = specialize(&rows, &constructor.name, arity);
                self.missing(&specialized, &[constructor.fields.as_slice(), types_rest].concat()).map(|mut witness| {
                    let rest = witness.split_off(arity);
                    let head = constructor.applied_to(witness);
                    [vec![head], rest].concat()
                })
            } else {
                // No row names it, so only the wildcard rows can match it;
                // its fields are not looked at, which is what keeps a
                // recursive type finite.
                self.missing(&default_rows(&rows), types_rest).map(|rest| {
                    let head = constructor.applied_to(vec![Pt::Wild; arity]);
                    [vec![head], rest].concat()
                })
            };
            if witness.is_some() {
                return witness;
            }
        }
        None
    }

    /// What a diagnostic says covers an unreachable arm.
    fn already_covered(&self, rows: &[Row], pattern: Option<&Pt>, types: &[S::Ty]) -> String {
        if rows.iter().any(|row| matches!(row[0], Pt::Wild)) {
            "_".to_string()
        } else if self.missing(rows, types).is_none()
            && types.first().is_some_and(|ty| self.signature.shape(ty).positions().is_empty())
        {
            "all constructors".to_string()
        } else {
            pattern.map_or_else(|| "_".to_string(), render)
        }
    }
}

fn is_present<T>(rows: &[Row], constructor: &Constructor<T>) -> bool {
    rows.iter().any(|row| matches!(&row[0], Pt::Con { name, .. } if *name == constructor.name))
}

/// Replaces every row whose first pattern is an or-pattern by one row per
/// alternative.
fn expand_or(rows: &[Row]) -> Vec<Row> {
    fn push(row: Row, expanded: &mut Vec<Row>) {
        match &row[0] {
            Pt::Or(alternatives) => {
                for alternative in alternatives {
                    let mut row = row.clone();
                    row[0] = alternative.clone();
                    push(row, expanded);
                }
            }
            _ => expanded.push(row),
        }
    }
    let mut expanded = Vec::new();
    for row in rows {
        push(row.clone(), &mut expanded);
    }
    expanded
}

/// The rows that can match a value built by constructor `name`, with its
/// fields in place of their first column.
fn specialize(rows: &[Row], name: &str, arity: usize) -> Vec<Row> {
    rows.iter()
        .filter_map(|row| match &row[0] {
            Pt::Wild => Some([vec![Pt::Wild; arity], row[1..].to_vec()].concat()),
            Pt::Con { name: head, fields, .. } if head == name => Some([fields.clone(), row[1..].to_vec()].concat()),
            _ => None,
        })
        .collect()
}

/// The rows that match whatever the first column holds, without it.
fn default_rows(rows: &[Row]) -> Vec<Row> {
    rows.iter().filter(|row| matches!(row[0], Pt::Wild)).map(|row| row[1..].to_vec()).collect()
}

/// Cuts `parts`, spans of positions, where a range of the first column starts or
/// ends, so that each row matches all of a piece or none of it. The pieces no
/// range holds are all alike to the rows, so only the first of them is kept.
fn split(rows: &[Row], parts: &[(i128, i128)]) -> Vec<(i128, i128)> {
    let ranges: Vec<(i128, i128)> = rows
        .iter()
        .filter_map(|row| match &row[0] {
            Pt::Range(range) => range.ends(),
            _ => None,
        })
        .collect();
    let mut pieces = Vec::new();
    let mut gap_kept = false;
    for &(first, last) in parts {
        let mut starts: Vec<i128> = ranges.iter().flat_map(|&(start, end)| [start, end + 1]).collect();
        starts.retain(|start| (first + 1..=last).contains(start));
        starts.push(first);
        starts.sort_unstable();
        starts.dedup();
        let ends = starts[1..].iter().map(|start| start - 1).chain([last]);
        for piece in starts.iter().copied().zip(ends) {
            let is_gap = !ranges.iter().any(|&(start, end)| start <= piece.0 && piece.1 <= end);
            if !(is_gap && gap_kept) {
                pieces.push(piece);
            }
            gap_kept |= is_gap;
        }
    }
    pieces
}

/// The rows that match the values of `piece`, one of `split`, without their
/// first column.
fn rows_over(rows: &[Row], piece: (i128, i128)) -> Vec<Row> {
    let matches = |head: &Pt| match head {
        Pt::Wild => true,
        Pt::Range(range) => range.ends().is_some_and(|(first, last)| first <= piece.0 && piece.1 <= last),
        _ => false,
    };
    rows.iter().filter(|row| matches(&row[0])).map(|row| row[1..].to_vec()).collect()
}

/// How a diagnostic shows the values of `piece`. One too wide to be worth
/// spelling out, such as every `i64` below zero, is `_`.
fn part_pattern<T>(shape: &Shape<T>, piece: (i128, i128)) -> Pt {
    const WIDEST_SHOWN: i128 = 0xFFFF;
    let (first, last) = piece;
    if shape.positions().contains(&piece) || last - first >= WIDEST_SHOWN {
        return Pt::Wild;
    }
    Pt::Range(ScalarRange { start: shape.scalar_at(first), end: shape.scalar_at(last), inclusive: true })
}

/// Whether a row whose first pattern is `row_head` matches every value that
/// `pattern` does, for a literal of a type without an order.
fn covers(row_head: &Pt, pattern: &Pt) -> bool {
    match (row_head, pattern) {
        (Pt::Wild, _) => true,
        (Pt::Value(covering), Pt::Value(covered)) => covering == covered,
        _ => false,
    }
}

fn render(pattern: &Pt) -> String {
    let list = |patterns: &[Pt], separator: &str| patterns.iter().map(render).collect::<Vec<_>>().join(separator);
    match pattern {
        Pt::Wild => "_".to_string(),
        Pt::Con { name, fields, .. } if fields.is_empty() && !name.is_empty() => name.clone(),
        Pt::Con { name, fields, names } if !names.is_empty() => {
            // A field that may hold anything says nothing about the witness.
            let mut shown: Vec<String> = names
                .iter()
                .zip(fields)
                .filter(|(_, field)| !matches!(field, Pt::Wild))
                .map(|(name, field)| format!("{name}: {}", render(field)))
                .collect();
            if shown.len() < names.len() {
                shown.push("..".to_string());
            }
            format!("{name} {{ {} }}", shown.join(", "))
        }
        Pt::Con { name, fields, .. } => format!("{name}({})", list(fields, ", ")),
        Pt::Value(key) => key.clone(),
        Pt::Range(range) => range.display(),
        Pt::Or(alternatives) => list(alternatives, " | "),
    }
}

/// Reads `pattern` as a pattern for a value of type `ty`, or `None` when it is
/// refutable in a way the analysis cannot follow (it then covers nothing).
fn lower<S: Signature>(pattern: &Pat, ty: &S::Ty, signature: &S) -> Option<Pt> {
    let shape = signature.shape(ty);
    match pattern {
        Pat::Wildcard(_) => Some(Pt::Wild),
        // A bare name is a unit variant when the type has one by that name,
        // and a binding otherwise -- the same rule the type checker binds by.
        Pat::Ident(name, _) => Some(match &shape {
            Shape::Closed(constructors) => constructors
                .iter()
                .find(|constructor| constructor.fields.is_empty() && short_name(&constructor.name) == name)
                .map_or(Pt::Wild, |constructor| constructor.applied_to(Vec::new())),
            _ => Pt::Wild,
        }),
        Pat::Binding { pattern, .. } | Pat::Reference { pattern, .. } => lower(pattern, ty, signature),
        Pat::Literal(literal, _) => {
            if let (Shape::Ints { .. } | Shape::Chars, Some(value)) = (&shape, scalar(pattern)) {
                return Some(Pt::Range(ScalarRange { start: value, end: value, inclusive: true }));
            }
            let key = literal_key(literal);
            match shape {
                Shape::Closed(constructors) => constructors
                    .iter()
                    .any(|constructor| constructor.name == key && constructor.fields.is_empty())
                    .then(|| Pt::Con { name: key, fields: Vec::new(), names: Vec::new() }),
                Shape::Open => Some(Pt::Value(key)),
                Shape::Ints { .. } | Shape::Chars | Shape::Unknown => None,
            }
        }
        // Only a `quote` template holds one, and substitution replaces it.
        Pat::Splice(..) => None,
        Pat::Range { start, end, inclusive, .. } => match shape {
            Shape::Ints { .. } | Shape::Chars => {
                let (start, end) = (scalar(start)?, scalar(end)?);
                Some(Pt::Range(ScalarRange { start, end, inclusive: *inclusive }))
            }
            _ => None,
        },
        Pat::Enum { path, fields, .. } => {
            let Shape::Closed(constructors) = shape else {
                return None;
            };
            let name = path.last()?;
            let constructor = constructors.iter().find(|constructor| short_name(&constructor.name) == name)?;
            let fields = lower_fields(fields, &constructor.fields, signature)?;
            Some(constructor.applied_to(fields))
        }
        Pat::Tuple(elements, _) => {
            let Shape::Closed(constructors) = shape else {
                return None;
            };
            let [constructor] = constructors.as_slice() else {
                return None;
            };
            let fields = lower_fields(elements, &constructor.fields, signature)?;
            Some(constructor.applied_to(fields))
        }
        Pat::Or(alternatives, _) => {
            alternatives.iter().map(|alternative| lower(alternative, ty, signature)).collect::<Option<_>>().map(Pt::Or)
        }
        Pat::Struct { path, fields, .. } => {
            let variant = match &shape {
                Shape::Closed(constructors) => constructors
                    .iter()
                    .find(|constructor| Some(short_name(&constructor.name)) == path.last().map(String::as_str)),
                _ => None,
            };
            let Some(constructor) = variant else {
                return is_irrefutable_pattern(pattern).then_some(Pt::Wild);
            };
            // The fields of `Line(i64)` have no names for `Line { x }` to give.
            if constructor.names.len() != constructor.fields.len() {
                return None;
            }
            // A field the pattern leaves out (`..`) matches anything.
            let fields = constructor.names.iter().zip(&constructor.fields).map(|(name, ty)| {
                match fields.iter().find(|(field, _)| field == name) {
                    Some((_, pattern)) => lower(pattern, ty, signature),
                    None => Some(Pt::Wild),
                }
            });
            Some(constructor.applied_to(fields.collect::<Option<_>>()?))
        }
    }
}

/// `patterns` lowered against `types`, if there is one pattern per type.
fn lower_fields<S: Signature>(patterns: &[Pat], types: &[S::Ty], signature: &S) -> Option<Vec<Pt>> {
    if patterns.len() != types.len() {
        return None;
    }
    patterns.iter().zip(types).map(|(pattern, ty)| lower(pattern, ty, signature)).collect()
}

fn short_name(name: &str) -> &str {
    name.rsplit("::").next().unwrap_or(name)
}

/// A literal that has a place in an order: an integer, or a character by its
/// code point.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Scalar {
    Int(i128),
    Char(char),
}

impl Scalar {
    fn position(self) -> i128 {
        match self {
            Scalar::Int(value) => value,
            Scalar::Char(value) => i128::from(u32::from(value)),
        }
    }
}

impl std::fmt::Display for Scalar {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Scalar::Int(value) => write!(f, "{value}"),
            Scalar::Char(value) => write!(f, "{value:?}"),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct ScalarRange {
    start: Scalar,
    end: Scalar,
    inclusive: bool,
}

impl ScalarRange {
    /// The positions of the first and the last value, or `None` when it is
    /// empty.
    fn ends(self) -> Option<(i128, i128)> {
        let start = self.start.position();
        let last = if self.inclusive { self.end.position() } else { self.end.position() - 1 };
        (start <= last).then_some((start, last))
    }

    /// The part of `span` the range holds, if any.
    fn clip(self, span: (i128, i128)) -> Option<(i128, i128)> {
        let (first, last) = self.ends()?;
        let (first, last) = (first.max(span.0), last.min(span.1));
        (first <= last).then_some((first, last))
    }

    fn display(&self) -> String {
        match self.inclusive {
            true if self.start == self.end => self.start.to_string(),
            true => format!("{}..={}", self.start, self.end),
            false => format!("{}..{}", self.start, self.end),
        }
    }
}

fn scalar(pattern: &Pat) -> Option<Scalar> {
    match pattern {
        Pat::Literal(Literal::Int(value), _) => Some(Scalar::Int(*value)),
        Pat::Literal(Literal::Char(value), _) => Some(Scalar::Char(*value)),
        _ => None,
    }
}

/// How a range pattern reads when no value matches it (`'z'..='a'`, `5..5`).
pub fn empty_range(pattern: &Pat) -> Option<String> {
    let Pat::Range { start, end, inclusive, .. } = pattern else { return None };
    let range = ScalarRange { start: scalar(start)?, end: scalar(end)?, inclusive: *inclusive };
    let comparable =
        matches!((range.start, range.end), (Scalar::Int(_), Scalar::Int(_)) | (Scalar::Char(_), Scalar::Char(_)));
    (comparable && range.ends().is_none()).then(|| range.display())
}

fn is_irrefutable_pattern(pattern: &Pat) -> bool {
    match pattern {
        Pat::Wildcard(_) | Pat::Ident(_, _) => true,
        Pat::Binding { pattern, .. } | Pat::Reference { pattern, .. } => is_irrefutable_pattern(pattern),
        Pat::Or(patterns, _) => patterns.iter().any(is_irrefutable_pattern),
        Pat::Struct { fields, .. } => fields.iter().all(|(_, pattern)| is_irrefutable_pattern(pattern)),
        Pat::Literal(_, _) | Pat::Tuple(_, _) | Pat::Enum { .. } | Pat::Range { .. } | Pat::Splice(..) => false,
    }
}

fn literal_key(literal: &Literal) -> String {
    match literal {
        Literal::Bool(value) => value.to_string(),
        Literal::Int(value) => value.to_string(),
        Literal::Float(value) => value.to_string(),
        Literal::String(value) => format!("{value:?}"),
        Literal::Char(value) => format!("{value:?}"),
    }
}
