use paco_diag::Reporter;
use paco_span::{SourceMap, Span};
use paco_syntax::ast::{AssocTypeDecl, Block, FnSignature, Item, Module, Param, Pat, TraitDecl, Ty};
use paco_syntax::fmt::format_module;
use paco_syntax::{lex::lex, parse::parse_unplaced};

#[test]
fn formats_a_trait_with_abstract_method_default_method_and_assoc_type() {
    let span = Span::new_root(0, 0);
    let module = Module {
        name: None,
        items: vec![Item::Trait(TraitDecl {
            name: "Shape".to_string(),
            generics: Vec::new(),
            methods: vec![
                FnSignature {
                    name: "area".to_string(),
                    generics: Vec::new(),
                    params: vec![Param {
                        pattern: Pat::Ident("self".to_string(), span),
                        ty: Ty::Path(vec!["Self".to_string()], span),
                        span,
                    }],
                    return_ty: Some(Ty::Path(vec!["float".to_string()], span)),
                    body: None,
                    attrs: Vec::new(),
                    span,
                },
                FnSignature {
                    name: "describe".to_string(),
                    generics: Vec::new(),
                    params: Vec::new(),
                    return_ty: None,
                    body: Some(Block { stmts: Vec::new(), tail: None, span }),
                    attrs: Vec::new(),
                    span,
                },
            ],
            consts: Vec::new(),
            assoc_types: vec![AssocTypeDecl { name: "Output".to_string(), bounds: Vec::new(), default: None, span }],
            is_pub: false,
            attrs: Vec::new(),
            span,
        })],
        span,
    };

    let output = format_module(&module, None);

    assert!(output.contains("trait Shape {"));
    assert!(output.contains("fn area(self) -> float;"));
    assert!(output.contains("fn describe() {}"));
    assert!(output.contains("type Output;"));
}

fn parse_source(source: &str) -> Module {
    let mut sources = SourceMap::new();
    let file = sources.add_file("main.paco", source);
    let mut reporter = Reporter::new();
    let tokens = lex(sources.source(file).expect("source map should hold the file just added"), file, &mut reporter);
    let module = parse_unplaced(&tokens, &mut reporter).expect("source should parse");
    assert!(!reporter.has_errors(), "{}", reporter.emit_to_string(&sources));
    module
}

#[test]
fn iter_fn_round_trips_through_parse_and_fmt() {
    let source = "iter fn counter() {\n    yield 1\n}\n";
    let module = parse_source(source);

    let Item::Fn(function) = &module.items[0] else {
        panic!("expected fn item");
    };
    assert!(function.is_iter);

    let formatted = format_module(&module, Some(source));
    assert!(formatted.contains("iter fn counter()"));

    let reformatted = parse_source(&formatted);
    let Item::Fn(function) = &reformatted.items[0] else {
        panic!("expected fn item");
    };
    assert!(function.is_iter);
}

#[test]
fn closures_round_trip_through_parse_and_fmt() {
    let source = "fn main() {\n    let f = |x: i64, y| x + y;\n    let g = || {\n        1\n    };\n}\n";
    let formatted = format_module(&parse_source(source), Some(source));
    assert!(formatted.contains("|x: i64, y| x + y"), "{formatted}");
    assert!(formatted.contains("|| {"), "{formatted}");
    assert_eq!(format_module(&parse_source(&formatted), Some(&formatted)), formatted);
}

#[test]
fn arrays_round_trip_through_parse_and_fmt() {
    let source = "const N: i64 = 4;\nstruct Mat { m: [[f32; N]; 4], one: [i64; N + 1] }\nfn main() {\n    let a: [i64; 0] = [];\n    let b = [[0.0; 4]; N];\n    let c = f<[u8; 3]>([1, 2, 3]);\n}\n";
    let formatted = format_module(&parse_source(source), Some(source));
    for part in ["[[f32; N]; 4]", "[i64; N + 1]", "[i64; 0] = []", "[[0.0; 4]; N]", "f<[u8; 3]>([1, 2, 3])"] {
        assert!(formatted.contains(part), "{part}: {formatted}");
    }
    assert_eq!(format_module(&parse_source(&formatted), Some(&formatted)), formatted);
}

#[test]
fn a_union_keeps_its_word_and_the_word_stays_a_name() {
    let source = "#[repr(C)]\npub union Bits {\n    pub whole: u32,\n    real: f32,\n}\n\nfn union(a: i64) -> i64 {\n    let union = a;\n    union\n}\n";
    assert_eq!(format_module(&parse_source(source), Some(source)), source);
}

#[test]
fn function_types_round_trip_through_parse_and_fmt() {
    let source = "struct S { op: fn(i64) -> i64, }\nfn make(n: i64) -> fn(i64, bool) -> fn() {\n    let f: fn(Vec<fn(string) -> string>) = |v| ();\n    f\n}\n";
    let module = parse_source(source);
    let Item::Fn(function) = &module.items[1] else { panic!("expected a function") };
    assert!(matches!(
        &function.return_ty,
        Some(Ty::Fn { params, return_ty: Some(ret), .. })
            if params.len() == 2 && matches!(ret.as_ref(), Ty::Fn { params, return_ty: None, .. } if params.is_empty())
    ));
    let formatted = format_module(&module, Some(source));
    assert!(formatted.contains("op: fn(i64) -> i64,"), "{formatted}");
    assert!(formatted.contains("-> fn(i64, bool) -> fn() {"), "{formatted}");
    assert!(formatted.contains("let f: fn(Vec<fn(string) -> string>) = |v| ();"), "{formatted}");
    assert_eq!(format_module(&parse_source(&formatted), Some(&formatted)), formatted);
}

#[test]
fn c_function_pointer_types_round_trip_through_parse_and_fmt() {
    let source = "extern \"C\" {\n    fn qsort(base: *mut i64, n: u64, size: u64, cmp: extern \"C\" fn(*const u8, *const u8) -> i32);\n}\nfn take(cb: unsafe extern \"C\" fn(i64) -> i64) -> i64 {\n    0\n}\n";
    let module = parse_source(source);
    let Item::Extern(block) = &module.items[0] else { panic!("expected an extern block") };
    let cmp_ty = &block.functions[0].params.last().unwrap().ty;
    assert!(matches!(cmp_ty, Ty::Fn { extern_abi: Some(abi), is_unsafe: false, .. } if abi == "C"));
    let Item::Fn(take) = &module.items[1] else { panic!("expected a function") };
    assert!(matches!(&take.params[0].ty, Ty::Fn { extern_abi: Some(abi), is_unsafe: true, .. } if abi == "C"));
    let formatted = format_module(&module, Some(source));
    assert!(formatted.contains("cmp: extern \"C\" fn(*const u8, *const u8) -> i32"), "{formatted}");
    assert!(formatted.contains("cb: unsafe extern \"C\" fn(i64) -> i64"), "{formatted}");
    assert_eq!(format_module(&parse_source(&formatted), Some(&formatted)), formatted);
}

#[test]
fn reference_patterns_round_trip_through_parse_and_fmt() {
    let source = "fn main() -> i64 {\n    match pair {\n        &(a, b) => a,\n        &mut Maybe::Some(x) => x,\n        _ => 0,\n    }\n}\n";
    let module = parse_source(source);
    let Item::Fn(function) = &module.items[0] else { panic!("expected a function") };
    let Some(tail) = &function.body.tail else { panic!("expected tail expression") };
    let paco_syntax::ast::Expr::Match { arms, .. } = tail.as_ref() else { panic!("expected match expression") };
    assert!(matches!(&arms[0].pattern, Pat::Reference { mutable: false, .. }));
    assert!(matches!(&arms[1].pattern, Pat::Reference { mutable: true, .. }));
    let formatted = format_module(&module, Some(source));
    assert!(formatted.contains("&(a, b)"), "{formatted}");
    assert!(formatted.contains("&mut Maybe::Some(x)"), "{formatted}");
    assert_eq!(format_module(&parse_source(&formatted), Some(&formatted)), formatted);
}

#[test]
fn formatter_emits_semicolons_and_is_idempotent() {
    let source = "module m;\nuse stdlib::io as sio;\nconst A: i64 = 1;\nstruct P { x: i64, const K: i64 = 2; }\nfn main() {\n    let mut y = 1;\n    let r = &mut y;\n    *r = 5;\n    if y > 0 { print(y); }\n    while false {}\n    loop { break; };\n    y\n}\n";
    let formatted = format_module(&parse_source(source), Some(source));
    assert!(formatted.starts_with("module m;\n"));
    assert!(formatted.contains("use stdlib::io as sio;"));
    assert!(formatted.contains("const A: i64 = 1;"));
    assert!(formatted.contains("    let r = &mut y;\n    *r = 5;\n"));
    assert!(formatted.contains("    while false {}\n"));
    assert!(formatted.contains("break;"));
    assert_eq!(format_module(&parse_source(&formatted), Some(&formatted)), formatted);
}

#[test]
fn bitwise_operators_round_trip_through_parse_and_fmt() {
    let source =
        "fn main() {\n    let m = (a | b) & ~c ^ d << 2 >> e;\n    let n = a & b == 0;\n    let o = (a + b) << 1;\n}\n";
    let formatted = format_module(&parse_source(source), Some(source));
    assert!(formatted.contains("(a | b) & ~c ^ d << 2 >> e"), "{formatted}");
    assert!(formatted.contains("a & b == 0"), "{formatted}");
    assert!(formatted.contains("a + b << 1"), "{formatted}");
    assert_eq!(format_module(&parse_source(&formatted), Some(&formatted)), formatted);
}

#[test]
fn compound_assignments_round_trip_through_parse_and_fmt() {
    let source = "fn main() {\n    x += 1;\n    y -= 2;\n    z *= 3;\n    w /= 4;\n    r %= 5;\n    m &= 6;\n    o |= 7;\n    p ^= 8;\n    v[i] <<= 1;\n    s.f >>= 2;\n}\n";
    let formatted = format_module(&parse_source(source), Some(source));
    assert_eq!(formatted, source);
}

#[test]
fn quote_splices_of_names_lists_patterns_and_arms_survive_a_format_round_trip() {
    let source = r#"fn f(t: type, n: string, xs: Vec<Code>, arms: Vec<Code>, p: Code) -> Code {
    let a = quote { #(t) { #(n): 1, #(xs) } };
    let b = quote { #(t)::#(n)(#(xs)) };
    let c = quote { #(t)::#(n) };
    let d = quote { #(p) => 1 };
    let e = quote { #(n): self.x };
    let f = quote { #(t)::#(n) { #(xs) } };
    let g = quote { #(t)::Rect { w: 1 } };
    quote { match self { #(p) => 0, #(arms) } }
}
"#;
    let first = format_module(&parse_source(source), Some(source));
    for form in [
        "#(t) { #(n): 1, #(xs) }",
        "#(t)::#(n)(#(xs))",
        "quote {#(t)::#(n)}",
        "quote {#(p) => 1}",
        "quote {#(n): self.x}",
        "quote {#(t)::#(n) { #(xs) }}",
        "quote {#(t)::Rect { w: 1 }}",
        "#(p) => 0,",
        "#(arms)",
    ] {
        assert!(first.contains(form), "{form:?} missing from:\n{first}");
    }
    assert_eq!(format_module(&parse_source(&first), Some(&first)), first);
}

#[test]
fn formats_enum_variant_values() {
    let formatted = format_module(&parse_source("enum Color{Red=4,Green,Blue=1+8}"), None);

    assert!(formatted.contains("Red = 4,"), "{formatted}");
    assert!(formatted.contains("Blue = 1 + 8"), "{formatted}");
}

#[test]
fn struct_literal_fields_use_the_shorthand_when_the_value_is_the_same_name() {
    let source = "fn main() {\n    let l = Linear { w: w, b, n: m, k: k.v };\n}\n";
    let formatted = format_module(&parse_source(source), Some(source));
    assert!(formatted.contains("Linear { w, b, n: m, k: k.v }"), "{formatted}");
    assert_eq!(format_module(&parse_source(&formatted), Some(&formatted)), formatted);
}

#[test]
fn pattern_fields_use_the_shorthand_when_they_bind_their_own_name() {
    let source =
        "fn f(s: Shape) {\n    match s {\n        Shape::Rect { w: w, h, d: _, .. } => {}\n        _ => {}\n    }\n}\n";
    let formatted = format_module(&parse_source(source), Some(source));
    assert!(formatted.contains("Shape::Rect { w, h, d: _, .. }"), "{formatted}");
    assert_eq!(format_module(&parse_source(&formatted), Some(&formatted)), formatted);
}

#[test]
fn a_quoted_field_keeps_its_long_form() {
    let source = "comptime fn f(t: type) -> Code {\n    quote { w: w }\n}\n";
    let formatted = format_module(&parse_source(source), Some(source));
    assert!(formatted.contains("w: w"), "{formatted}");
    assert_eq!(format_module(&parse_source(&formatted), Some(&formatted)), formatted);
}

#[test]
fn qualified_methods_blocks_round_trip_through_parse_and_fmt() {
    let source = "methods AppError: From<IoError> {\n    fn from(e: IoError) -> AppError {\n        AppError::Io(e)\n    }\n}\n\n\
                  methods Grid: Index<(i64, i64)> {\n    type Output = f64;\n\n    fn index(&self, i: (i64, i64)) -> &f64 {\n        &self.cells[0]\n    }\n}\n\n\
                  methods Guard: Drop {\n    fn drop(&mut self) {}\n}\n\n\
                  methods Token: Secret {}\n";
    assert_eq!(format_module(&parse_source(source), Some(source)), source);
}

#[test]
fn associated_type_bounds_round_trip_through_parse_and_fmt() {
    let source = "trait Graph {\n    type Node: Eq + Into<i64>;\n    type Edge;\n}\n";
    assert_eq!(format_module(&parse_source(source), Some(source)), source);
}

#[test]
fn associated_type_bindings_round_trip_through_parse_and_fmt() {
    let source = "fn total<I: Iter<Item = i64>>(items: I) -> i64 {\n    0\n}\n";
    assert_eq!(format_module(&parse_source(source), Some(source)), source);
}

#[test]
fn declarations_keep_their_attributes_visibility_and_qualifiers() {
    let source = r#"#[link(name = "m")]
extern "C" {
    #[nonblocking]
    fn cbrt(x: f64) -> f64;
}

#[repr(C)]
#[derive(Copy, Clone)]
pub struct P {
    #[serde(rename = "first")]
    pub a: u8,
    b: u64,
}

#[repr(u8)]
pub enum Color {
    #[default]
    Red = 4,
    Green,
}

#[allow(needless_move_self)]
methods P {
    pub fn first(self) -> u8 {
        self.a
    }
}

pub trait Grad {
    type Tangent;

    fn zero(&self) -> i64;
}

pub const LIMIT: i64 = 3;

#[test]
fn checks() {}

pub comptime fn five() -> i64 {
    5
}

iter fn numbers() -> i64 {
    yield 1
}

#[derivative(of = five)]
pub unsafe extern "C" fn exported() {}

fn main() {
    let sizes = size_of<P>();
}
"#;

    assert_eq!(format_module(&parse_source(source), Some(source)), source);
}

#[test]
fn escapes_keep_their_spelling_and_their_value() {
    let source = "#[link(name = \"m\\u{41}\", id = 0x1F)]\nfn main() {\n    let s = \"a\\0b\\u{e9}é\\u{0}\\\\u{e9}\\\"'\";\n    let c = ('\\0', '\\u{200b}', '\\'', '\"');\n    match c {\n        '\\u{41}' => 1,\n        _ => 2,\n    }\n}\n";

    let formatted = format_module(&parse_source(source), Some(source));

    for literal in [
        r#""m\u{41}", id = 0x1F"#,
        r#""a\0b\u{e9}é\u{0}\\u{e9}\"'""#,
        r"'\0'",
        r"'\u{200b}'",
        r"'\''",
        "'\"'",
        r"'\u{41}'",
    ] {
        assert!(formatted.contains(literal), "{literal}: {formatted}");
    }
    assert_eq!(format_module(&parse_source(&formatted), Some(&formatted)), formatted);
}

#[test]
fn a_trait_keeps_its_default_methods_and_where_clause() {
    let source = r#"trait Shape {
    type Unit;

    fn area(&self) -> i64;

    fn twice(&self) -> i64 {
        self.area() * 2
    }

    fn best(self) -> Self::Unit where Self::Unit: Ord;
}

fn main() {
    let v = numbers().map(|n| n).collect<Vec<i64>>();
}
"#;

    assert_eq!(format_module(&parse_source(source), Some(source)), source);
}

#[test]
fn select_arms_round_trip_through_parse_and_fmt() {
    let source = "fn main() {\n    select {\n        v = rx.recv() => print(v),\n        _ = tx.send(Item { id: 1 }) => {\n            \
                  stop();\n        }\n        timeout(limit) => match state {\n            _ => 1,\n        },\n        \
                  default => {}\n    }\n}\n";
    assert_eq!(format_module(&parse_source(source), Some(source)), source);
}

#[test]
fn a_struct_literal_keeps_its_parentheses_only_where_the_header_needs_them() {
    let source = "fn main() {
    if s == (S { n: 1 }) {}
    while (S { n: 1 }).n == f(S { n: 1 }) {}
    match (S { n: 1 }) {
        s if s == S { n: 1 } => S { n: 2 },
    }
}
";
    assert_eq!(format_module(&parse_source(source), Some(source)), source);
}

#[test]
fn a_receiver_keeps_its_lifetime() {
    let source = "struct Table {\n    rows: Vec<i64>,\n\n    fn row<'a>(&'a self, at: &i64) -> &'a i64 {\n        &self.rows[*at]\n    }\n\n    fn slot<'a>(&'a mut self, at: &i64) -> &'a mut i64 {\n        &mut self.rows[*at]\n    }\n}\n";
    assert_eq!(format_module(&parse_source(source), Some(source)), source);
}

#[test]
fn a_constant_keeps_its_attributes() {
    let source = "#[deprecated(replace = \"LIMIT\")]\npub const MAX: i64 = 9;\n";
    let mut sources = SourceMap::new();
    let file = sources.add_file("a.paco", source);
    let mut reporter = Reporter::new();
    let module = parse_unplaced(&lex(source, file, &mut reporter), &mut reporter).unwrap();
    assert_eq!(format_module(&module, Some(source)), source);
}

#[test]
fn an_arm_that_goes_on_after_a_block_keeps_its_parentheses() {
    let source = "fn f(n: i64) -> i64 {\n    match n {\n        0 => (if true {\n            1\n        } else {\n            2\n        } + 3),\n        _ => 1,\n    }\n}\n";
    assert_eq!(format_module(&parse_source(source), Some(source)), source);
}

#[test]
fn an_arm_that_goes_on_after_a_block_through_a_chain_round_trips() {
    for body in [
        "(if a { 1 } else { 2 }).max(3) + 3",
        "(if a { x } else { y })[0]",
        "(if a { f } else { g })(1)",
        "(if a { f } else { g })(1).abs()",
        "if a { x } else { y }.len()",
        "if a { x } else { y }.items[0]",
    ] {
        let source = format!("fn f() {{\n    match n {{\n        0 => {body},\n        _ => 1,\n    }}\n}}\n");
        let once = format_module(&parse_source(&source), None);
        assert_eq!(format_module(&parse_source(&once), None), once, "{body}");
    }
}
