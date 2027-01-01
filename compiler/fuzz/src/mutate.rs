//! Changes to a Paco program that leave a program: byte mutations of a source
//! almost never get past the parser, so `check` and `lower` use these.
//!
//! The syntax tree says where the pieces are and the edits are made in the text,
//! so what isn't touched, comments and `for` loops included, stays as written.

use std::ops::Range;

use paco_driver::with_deep_stack;
use paco_span::Span;
use paco_syntax::ast::{Expr, Item, Module, Stmt, Visit, walk_expr, walk_item, walk_stmt};
use paco_syntax::parse::expr_span;

/// How many changes are tried before giving the input back as it was.
const ATTEMPTS: usize = 8;

/// Where the pieces of a program are in its text.
#[derive(Default)]
struct Pieces {
    expressions: Vec<Range<usize>>,
    statements: Vec<Range<usize>>,
    items: Vec<Range<usize>>,
    /// Names of types, where they are used.
    types: Vec<Range<usize>>,
}

impl Pieces {
    fn of(source: &str) -> Option<Self> {
        let (module, _) = crate::parse(source)?;
        let mut pieces = Self::default();
        pieces.visit_module(&module);
        pieces.add_types(source, &module);
        let is_text = |range: &Range<usize>| !range.is_empty() && source.get(range.clone()).is_some();
        for ranges in [&mut pieces.expressions, &mut pieces.statements, &mut pieces.items, &mut pieces.types] {
            ranges.retain(is_text);
        }
        Some(pieces)
    }

    /// The words of the source that name a primitive or a type the module
    /// declares.
    fn add_types(&mut self, source: &str, module: &Module) {
        let declared: Vec<&str> = module
            .items
            .iter()
            .filter_map(|item| match item {
                Item::Struct(decl) => Some(decl.name.as_str()),
                Item::Enum(decl) => Some(decl.name.as_str()),
                Item::Trait(decl) => Some(decl.name.as_str()),
                _ => None,
            })
            .collect();
        let is_word = |ch: char| ch.is_alphanumeric() || ch == '_';
        let mut start = 0;
        for word in source.split(|ch| !is_word(ch)) {
            if TYPES.contains(&word) || declared.contains(&word) {
                self.types.push(start..start + word.len());
            }
            start += word.len();
            start += source[start..].chars().next().map_or(0, char::len_utf8);
        }
    }
}

const TYPES: &[&str] = &[
    "i8",
    "i16",
    "i32",
    "i64",
    "u8",
    "u16",
    "u32",
    "u64",
    "f16",
    "bf16",
    "f32",
    "f64",
    "f8e4m3",
    "f8e5m2",
    "bool",
    "char",
    "string",
    "Option",
    "Result",
    "Vec",
    "Map",
    "Set",
    "Box",
    "Rc",
    "Arc",
    "Cell",
    "RefCell",
    "Mutex",
    "RwLock",
    "Range",
    "StringBuf",
    "Self",
    "T",
];

fn range(span: Span) -> Range<usize> {
    span.start()..span.end()
}

impl Visit for Pieces {
    fn visit_item(&mut self, item: &Item) {
        let span = match item {
            Item::Fn(decl) => decl.span,
            Item::Struct(decl) => decl.span,
            Item::Enum(decl) => decl.span,
            Item::Trait(decl) => decl.span,
            Item::Methods(block) => block.span,
            Item::Extern(block) => block.span,
            Item::Const(decl) => decl.span,
            Item::Use(decl) => decl.span,
        };
        self.items.push(range(span));
        walk_item(self, item);
    }

    fn visit_stmt(&mut self, statement: &Stmt) {
        match statement {
            Stmt::Let(statement) => self.statements.push(range(statement.span)),
            Stmt::Expr(expr) => self.statements.push(range(expr_span(expr))),
            Stmt::Item(_) => {}
        }
        walk_stmt(self, statement);
    }

    fn visit_expr(&mut self, expr: &Expr) {
        self.expressions.push(range(expr_span(expr)));
        walk_expr(self, expr);
    }
}

/// A small generator (xorshift): the run has to depend on the seed alone.
struct Random(u32);

impl Random {
    fn below(&mut self, limit: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 17;
        self.0 ^= self.0 << 5;
        self.0 as usize % limit.max(1)
    }

    fn pick<T: Clone>(&mut self, items: &[T]) -> Option<T> {
        if items.is_empty() { None } else { Some(items[self.below(items.len())].clone()) }
    }
}

/// `fuzz_mutator!`'s function: changes the program in `data[..size]` and returns
/// its new length.
pub fn mutate(data: &mut [u8], size: usize, max_size: usize, seed: u32) -> usize {
    let Ok(source) = std::str::from_utf8(&data[..size]) else {
        return libfuzzer_sys::fuzzer_mutate(data, size, max_size);
    };
    let changed = with_deep_stack(|| {
        let pieces = Pieces::of(source)?;
        let mut random = Random(seed | 1);
        attempt(max_size, || change(source, &pieces, &mut random))
    })
    .expect("a deep stack");
    match changed {
        Some(text) => {
            data[..text.len()].copy_from_slice(text.as_bytes());
            text.len()
        }
        None => size,
    }
}

/// `fuzz_crossover!`'s function: the first program with an expression or an item
/// of the second.
pub fn crossover(first: &[u8], second: &[u8], out: &mut [u8], seed: u32) -> usize {
    let (Ok(first), Ok(second)) = (std::str::from_utf8(first), std::str::from_utf8(second)) else { return 0 };
    let max_size = out.len();
    let crossed = with_deep_stack(|| {
        let (into, from) = (Pieces::of(first)?, Pieces::of(second)?);
        let mut random = Random(seed | 1);
        attempt(max_size, || {
            if random.below(4) == 0 {
                let item = random.pick(&from.items)?;
                return Some(format!("{first}\n{}\n", &second[item]));
            }
            let expression = random.pick(&from.expressions)?;
            Some(replace(first, random.pick(&into.expressions)?, &second[expression]))
        })
    })
    .expect("a deep stack");
    let Some(text) = crossed else { return 0 };
    out[..text.len()].copy_from_slice(text.as_bytes());
    text.len()
}

/// The first of a few changes that fits and still parses.
fn attempt(max_size: usize, mut change: impl FnMut() -> Option<String>) -> Option<String> {
    (0..ATTEMPTS).filter_map(|_| change()).find(|text| text.len() <= max_size && crate::parse(text).is_some())
}

fn replace(source: &str, range: Range<usize>, text: &str) -> String {
    format!("{}{text}{}", &source[..range.start], &source[range.end..])
}

fn change(source: &str, pieces: &Pieces, random: &mut Random) -> Option<String> {
    match random.below(8) {
        // One expression in the place of another.
        0 | 1 => {
            let (from, to) = (random.pick(&pieces.expressions)?, random.pick(&pieces.expressions)?);
            Some(replace(source, to, &source[from]))
        }
        // Two expressions that change places.
        2 => {
            let (a, b) = (random.pick(&pieces.expressions)?, random.pick(&pieces.expressions)?);
            let (first, second) = if a.start <= b.start { (a, b) } else { (b, a) };
            if first.end > second.start {
                return None;
            }
            let swapped = replace(source, second.clone(), &source[first.clone()]);
            Some(replace(&swapped, first, &source[second]))
        }
        3 => Some(replace(source, random.pick(&pieces.statements)?, "")),
        4 => {
            let item = random.pick(&pieces.items)?;
            Some(format!("{source}\n{}\n", &source[item]))
        }
        5 => {
            let to = random.pick(&pieces.types)?;
            let name = match random.pick(&pieces.types) {
                Some(used) if random.below(2) == 0 => &source[used],
                _ => random.pick(TYPES)?,
            };
            Some(replace(source, to, name))
        }
        6 => {
            let to = random.pick(&pieces.expressions)?;
            let literal = random.pick(&["0", "1", "-1", "2.5", "\"\"", "'a'", "true", "()", "None", "{}", "|x| x"])?;
            Some(replace(source, to, literal))
        }
        _ => {
            let to = random.pick(&pieces.expressions)?;
            let (before, after) = random.pick(&[
                ("&", ""),
                ("&mut ", ""),
                ("*", ""),
                ("-", ""),
                ("", "?"),
                ("", ".clone()"),
                ("Some(", ")"),
                ("Box::new(", ")"),
                ("(", ", 1)"),
                ("{ ", " }"),
                ("spawn ", ""),
                ("move || ", ""),
                ("return ", ""),
                ("", " as i32"),
            ])?;
            let inner = format!("{before}{}{after}", &source[to.clone()]);
            Some(replace(source, to, &inner))
        }
    }
}
