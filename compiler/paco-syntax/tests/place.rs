use std::collections::HashSet;

use paco_diag::Reporter;
use paco_span::{Definition, FileId, Node, NodeId, SourceMap, Span};
use paco_syntax::ast::{Block, Expr, FnDecl, Item, Module, Visit, walk_block, walk_expr, walk_fn_decl};
use paco_syntax::lex::lex;
use paco_syntax::parse::{expr_span, parse_into, ty_span};
use paco_syntax::place::number_generated;

const FUNCTION: &str = "/// Counts.
#[test]
fn count<T: Clone>(items: &Vec<T>, limit: i64) -> i64 {
    let mut total = 0;
    for item in items {
        match total {
            0 | 1 => total += 1,
            n if n < limit => { total = n + (|x: i64| x * 2)(n); }
            _ => break,
        }
    }
    total + limit
}
";

fn parse(source: &str) -> (Module, SourceMap) {
    let mut sources = SourceMap::new();
    let file = sources.add_file("main.paco", source);
    let mut reporter = Reporter::new();
    let tokens = lex(source, file, &mut reporter);
    let module = parse_into(&mut sources, &tokens, &mut reporter)
        .unwrap_or_else(|_| panic!("{}", reporter.emit_to_string(&sources)));
    (module, sources)
}

/// Every function, block and expression below a function, in source order.
#[derive(Default)]
struct Spans(Vec<Span>);

impl Visit for Spans {
    fn visit_fn_decl(&mut self, function: &FnDecl) {
        self.0.push(function.span);
        walk_fn_decl(self, function);
    }

    fn visit_block(&mut self, block: &Block) {
        self.0.push(block.span);
        walk_block(self, block);
    }

    fn visit_expr(&mut self, expr: &Expr) {
        // A block is one node, visited as an expression and as a block.
        if !matches!(expr, Expr::Block(_)) {
            self.0.push(expr_span(expr));
        }
        walk_expr(self, expr);
    }
}

fn spans(module: &Module) -> Vec<Span> {
    let mut spans = Spans::default();
    spans.visit_module(module);
    spans.0
}

fn numbers(spans: &[Span]) -> Vec<NodeId> {
    spans.iter().map(|span| span.node().expect("every node has a number")).collect()
}

/// What a result about a node of `FUNCTION` depends on.
fn identities(source: &str) -> Vec<(u32, usize, usize)> {
    let (module, _) = parse(source);
    let count = module.items.into_iter().find(|item| matches!(item, Item::Fn(function) if function.name == "count"));
    let module = Module { name: None, items: Vec::from_iter(count), span: Span::new_root(0, 0) };
    let spans = spans(&module);
    numbers(&spans).iter().zip(&spans).map(|(node, span)| (node.index, span.start(), span.end())).collect()
}

#[test]
fn a_function_has_the_same_numbers_and_positions_wherever_it_is() {
    let alone = identities(FUNCTION);
    assert!(alone.len() > 20, "{alone:?}");
    for before in ["\n\n", "// é\n", "struct Point { x: i64 }\nfn first() { let a = 1; }\n"] {
        assert_eq!(identities(&format!("{before}{FUNCTION}")), alone, "after {before:?}");
    }
}

#[test]
fn a_source_map_finds_the_text_of_a_moved_node() {
    let source = format!("fn first() {{}}\n\n{FUNCTION}");
    let (module, sources) = parse(&source);
    let texts: Vec<_> = spans(&module).into_iter().map(|span| sources.text(span).unwrap()).collect();
    assert!(texts.contains(&"total + limit"), "{texts:?}");
    let sum = spans(&module).into_iter().find(|span| sources.text(*span) == Some("total + limit")).unwrap();
    let location = sources.location(sum).unwrap();
    assert_eq!((location.start.line, location.start.column), (14, 5));
}

#[test]
fn no_two_nodes_of_a_file_have_the_same_number() {
    let source = format!(
        "{FUNCTION}struct S {{ x: i64, fn a(&self) -> i64 {{ self.x }} fn b(&self) -> i64 {{ self.x }} }}
methods S {{ fn c(&self) -> i64 {{ self.a() + self.b() }} }}
trait T {{ fn d(&self) -> i64 {{ 1 + 2 }} }}"
    );
    let (module, _) = parse(&source);
    let numbers = numbers(&spans(&module));
    assert_eq!(numbers.iter().collect::<HashSet<_>>().len(), numbers.len());
}

#[test]
fn generated_definitions_are_numbered_apart_from_the_file_they_join() {
    let (module, _) = parse(FUNCTION);
    let written: HashSet<_> = numbers(&spans(&module)).into_iter().collect();
    let mut generated = module.clone();
    let before = spans(&generated);
    number_generated(&mut generated.items, FileId::ROOT);
    let after = spans(&generated);
    assert_eq!(after, before, "the positions stay those of the template");
    assert!(numbers(&after).iter().all(|node| !written.contains(node)));
    assert_eq!(numbers(&after)[0].definition, Definition::new(FileId::ROOT, Definition::FIRST_GENERATED));
}

/// `Code::ident` and `Code::join` read text that is in no file.
#[test]
fn a_node_that_is_in_no_file_has_the_place_of_its_generated_item() {
    let (module, _) = parse(FUNCTION);
    let mut generated = module.clone();
    let Item::Fn(function) = &mut generated.items[0] else { panic!("{module:?}") };
    let item = function.span;
    function.body.tail = Some(Box::new(Expr::Ident("total".to_string(), Span::new_root(0, 5))));
    number_generated(&mut generated.items, FileId::ROOT);
    let Item::Fn(function) = &generated.items[0] else { panic!("{module:?}") };
    assert_eq!(expr_span(function.body.tail.as_ref().unwrap()), item);
}

#[test]
fn the_type_of_self_keeps_its_place_outside_of_the_method() {
    let source = "// é\nstruct Pair { x: i64 }\nmethods Pair { fn new() -> Pair { Self { x: 1 } } }\n";
    let (module, sources) = parse(source);
    let Item::Methods(block) = &module.items[1] else { panic!("{module:?}") };
    let Some(Expr::StructLiteral { ty, .. }) = block.methods[0].body.tail.as_deref() else { panic!("{block:?}") };
    let Some(place) = sources.text(ty_span(ty)) else { panic!("{ty:?}") };
    assert!(["Self", "Pair"].contains(&place), "{place}");
}
