//! `dump_matches matches <file>`: the text that `selfhost/` must print for the
//! same file, as `paco-syntax`'s example does for the tokens and the syntax
//! tree.

use std::{fmt::Write as _, process::ExitCode};

use paco_diag::Reporter;
use paco_match::{Constructor, Shape, Signature, analyze_match, empty_range, missed_by};
use paco_span::SourceMap;
use paco_syntax::ast::{EnumDecl, Expr, Item, Literal, MatchArm, Module, Pat, VariantFields, Visit, walk_expr};
use paco_syntax::{lex::lex, parse::parse_unplaced};

#[allow(dead_code, reason = "the differential test includes this file as a module and calls `run`")]
fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [command, path] = args.as_slice() else {
        eprintln!("usage: dump_matches matches <file>");
        return ExitCode::from(2);
    };
    let source = match std::fs::read_to_string(path) {
        Ok(source) => source,
        Err(error) => {
            eprintln!("{path}: {error}");
            return ExitCode::from(2);
        }
    };
    match run(command, path, &source) {
        Ok(text) => {
            print!("{text}");
            ExitCode::SUCCESS
        }
        Err(diagnostics) => {
            eprint!("{diagnostics}");
            ExitCode::FAILURE
        }
    }
}

/// The analysis of every `match` in `source`, or the diagnostics when it has
/// syntax errors.
pub fn run(_command: &str, path: &str, source: &str) -> Result<String, String> {
    let mut sources = SourceMap::new();
    let file = sources.add_file(path, source);
    let mut reporter = Reporter::new();
    let tokens = lex(source, file, &mut reporter);
    let module = parse_unplaced(&tokens, &mut reporter);
    match module {
        Ok(module) if !reporter.has_errors() => Ok(dump_matches(&module)),
        _ => Err(reporter.emit_to_string(&sources)),
    }
}

/// A few lines per `match`, in source order: what no arm covers, then what
/// each arm leaves out, whether its range is empty and what makes it
/// unreachable.
fn dump_matches(module: &Module) -> String {
    let mut dump = Dump { shapes: PatternShapes { module }, out: String::new() };
    dump.visit_module(module);
    dump.out
}

struct Dump<'a> {
    shapes: PatternShapes<'a>,
    out: String,
}

impl Visit for Dump<'_> {
    fn visit_expr(&mut self, expr: &Expr) {
        if let Expr::Match { arms, span, .. } = expr {
            let _ = writeln!(self.out, "{}..{}", span.start(), span.end());
            self.arms(arms);
        }
        walk_expr(self, expr);
    }
}

impl Dump<'_> {
    fn arms(&mut self, arms: &[MatchArm]) {
        let column: Vec<Pat> = arms.iter().map(|arm| arm.pattern.clone()).collect();
        let report = analyze_match(arms, &column, &self.shapes);
        if let Some(witness) = report.missing_witness {
            let _ = writeln!(self.out, "  missing {witness}");
        }
        for (index, arm) in arms.iter().enumerate() {
            if let Some(missed) = missed_by(&arm.pattern, &column, &self.shapes) {
                let _ = writeln!(self.out, "  {index} misses {missed}");
            }
            if let Some(range) = empty_range(&arm.pattern) {
                let _ = writeln!(self.out, "  {index} is empty: {range}");
            }
        }
        for arm in report.unreachable_arms {
            let _ = writeln!(self.out, "  {} unreachable: {}", arm.index, arm.witness.unwrap_or_default());
        }
    }
}

/// Reads the type of a value off the patterns it is matched with, since there
/// is no type checker here: a type is the list of those patterns.
struct PatternShapes<'a> {
    module: &'a Module,
}

impl Signature for PatternShapes<'_> {
    type Ty = Vec<Pat>;

    fn shape(&self, column: &Vec<Pat>) -> Shape<Vec<Pat>> {
        let mut heads = Vec::new();
        for pattern in column {
            push_heads(pattern, &mut heads);
        }
        for head in &heads {
            match head {
                Pat::Literal(Literal::Bool(_), _) => {
                    return Shape::Closed(vec![constructor("true", 0, &heads), constructor("false", 0, &heads)]);
                }
                Pat::Literal(Literal::Int(_), _) => return ints(&heads),
                Pat::Literal(Literal::Char(_), _) => return Shape::Chars,
                Pat::Literal(..) => return Shape::Open,
                Pat::Range { start, .. } => {
                    return if matches!(**start, Pat::Literal(Literal::Char(_), _)) {
                        Shape::Chars
                    } else {
                        ints(&heads)
                    };
                }
                Pat::Tuple(items, _) => return Shape::Closed(vec![constructor("", items.len(), &heads)]),
                Pat::Enum { path, .. } | Pat::Struct { path, .. } => return self.named(path, &heads),
                Pat::Ident(name, _) if name == "None" => return option(&heads),
                _ => {}
            }
        }
        Shape::Unknown
    }
}

impl PatternShapes<'_> {
    /// The type that has the constructor `path`.
    fn named(&self, path: &[String], heads: &[&Pat]) -> Shape<Vec<Pat>> {
        let [.., last] = path else { return Shape::Unknown };
        if let [.., name, _] = path
            && let Some(declared) = self.enum_named(name)
        {
            let constructors = declared.variants.iter().map(|variant| {
                let full = format!("{name}::{}", variant.name);
                match &variant.fields {
                    VariantFields::Unit => constructor(&full, 0, heads),
                    VariantFields::Tuple(types) => constructor(&full, types.len(), heads),
                    VariantFields::Struct(fields) => {
                        with_names(&full, fields.iter().map(|field| field.name.clone()).collect(), heads)
                    }
                }
            });
            return Shape::Closed(constructors.collect());
        }
        match last.as_str() {
            "Some" | "None" => return option(heads),
            "Ok" | "Err" => {
                return Shape::Closed(vec![constructor("Result::Ok", 1, heads), constructor("Result::Err", 1, heads)]);
            }
            _ => {}
        }
        for item in &self.module.items {
            if let Item::Struct(declared) = item
                && declared.name == *last
            {
                let names = declared.fields.iter().map(|field| field.name.clone()).collect();
                return Shape::Closed(vec![with_names(last, names, heads)]);
            }
        }
        Shape::Unknown
    }

    fn enum_named(&self, name: &str) -> Option<&EnumDecl> {
        self.module.items.iter().find_map(|item| match item {
            Item::Enum(declared) if declared.name == name => Some(declared),
            _ => None,
        })
    }
}

/// `i8` when every integer in `heads` is one, so that arms can cover the whole
/// type, and `i64` otherwise.
fn ints(heads: &[&Pat]) -> Shape<Vec<Pat>> {
    let fits = |pattern: &Pat| match pattern {
        Pat::Literal(Literal::Int(value), _) => i8::try_from(*value).is_ok(),
        _ => true,
    };
    let small = heads.iter().all(|head| match head {
        Pat::Range { start, end, .. } => fits(start) && fits(end),
        head => fits(head),
    });
    if small {
        Shape::Ints { min: i8::MIN.into(), max: i8::MAX.into() }
    } else {
        Shape::Ints { min: i64::MIN.into(), max: i64::MAX.into() }
    }
}

fn option(heads: &[&Pat]) -> Shape<Vec<Pat>> {
    Shape::Closed(vec![constructor("Option::Some", 1, heads), constructor("Option::None", 0, heads)])
}

/// The constructor `name` with `arity` fields in order, each of the type that
/// the patterns in its place have.
fn constructor(name: &str, arity: usize, heads: &[&Pat]) -> Constructor<Vec<Pat>> {
    let mut fields = vec![Vec::new(); arity];
    for head in heads {
        let items = match head {
            Pat::Tuple(items, _) if name.is_empty() => items,
            Pat::Enum { path, fields, .. } if path.last().map(String::as_str) == name.rsplit("::").next() => fields,
            _ => continue,
        };
        for (field, item) in fields.iter_mut().zip(items) {
            field.push(item.clone());
        }
    }
    Constructor { name: name.to_string(), fields, names: Vec::new() }
}

/// As `constructor`, for fields with `names`.
fn with_names(name: &str, names: Vec<String>, heads: &[&Pat]) -> Constructor<Vec<Pat>> {
    let mut fields = vec![Vec::new(); names.len()];
    for head in heads {
        let Pat::Struct { path, fields: patterns, .. } = head else { continue };
        if path.last().map(String::as_str) != name.rsplit("::").next() {
            continue;
        }
        for (field, name) in fields.iter_mut().zip(&names) {
            field.extend(patterns.iter().filter(|(written, _)| written == name).map(|(_, pattern)| pattern.clone()));
        }
    }
    Constructor { name: name.to_string(), fields, names }
}

/// Adds the patterns that `pattern` stands for: the alternatives of an
/// or-pattern, and what a binding or a reference wraps.
fn push_heads<'p>(pattern: &'p Pat, heads: &mut Vec<&'p Pat>) {
    match pattern {
        Pat::Or(alternatives, _) => {
            for alternative in alternatives {
                push_heads(alternative, heads);
            }
        }
        Pat::Binding { pattern, .. } | Pat::Reference { pattern, .. } => push_heads(pattern, heads),
        _ => heads.push(pattern),
    }
}
