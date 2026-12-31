use paco_diag::Reporter;
use paco_mir::{
    BasicBlockId, Body, Constant, Local, Operand, Place, Profile, Statement, Terminator, TypeLayouts, TypeRegistry,
};
use paco_span::SourceMap;
use paco_syntax::ast::Item;
use paco_syntax::{lex::lex, parse::parse_module};
use paco_types::infer_module;

const DECLS: &str = "enum Result<T, E> { Ok(T), Err(E) }
fn step(n: i64) -> Result<string, string> { Result::Ok(\"step\") }";

/// `f` as lowered, and after its exits were shared.
fn lower_and_share(source: &str) -> (Body, Body) {
    lower_and(&format!("{DECLS}\n{source}"), paco_mir::share_exits)
}

/// The function `f` of `source` as lowered, and after `change`.
pub fn lower_and(source: &str, change: impl FnOnce(&mut [(String, Body)], &TypeLayouts<'_>)) -> (Body, Body) {
    let mut sources = SourceMap::new();
    let file = sources.add_file("main.paco", source);
    let mut reporter = Reporter::new();
    let tokens = lex(sources.source(file).expect("source map should hold the file just added"), file, &mut reporter);
    let module = parse_module(&tokens, &mut reporter).expect("source should parse");
    assert!(!reporter.has_errors(), "{}", reporter.emit_to_string(&sources));
    let layouts = TypeLayouts::from_module(&module);
    let typed = infer_module(&module, &mut reporter).expect("module should type-check");
    let drops = paco_borrow::analyze_module(&module, &mut reporter).expect("module should borrow-check");
    let registry = TypeRegistry::from_module(&module);
    let function = module
        .items
        .iter()
        .find_map(|item| match item {
            Item::Fn(function) if function.name == "f" => Some(function),
            _ => None,
        })
        .expect("the source declares `f`");
    let lowered = paco_mir::lower_function(function, &typed, &registry, &drops, &layouts, Profile::Debug).0;
    let mut bodies = vec![("f".to_string(), lowered.clone())];
    change(&mut bodies, &layouts);
    (lowered, bodies.remove(0).1)
}

fn steps(count: usize) -> String {
    (0..count).map(|index| format!("let x{index} = step({index})?;\n")).collect()
}

fn drops(body: &Body) -> usize {
    let statements = body.blocks.iter().flat_map(|block| &block.statements);
    statements.filter(|statement| matches!(statement, Statement::Drop(_))).count()
}

/// The drops on each path from the entry to a `Return`, in order. The
/// functions here have no loops, so there are finitely many.
fn drops_by_path(body: &Body) -> Vec<Vec<Local>> {
    let mut found = Vec::new();
    let mut pending = vec![(BasicBlockId(0), Vec::new())];
    while let Some((id, mut dropped)) = pending.pop() {
        let block = &body.blocks[id.0 as usize];
        dropped.extend(block.statements.iter().filter_map(|statement| match statement {
            Statement::Drop(Place::Local(local)) => Some(*local),
            _ => None,
        }));
        match &block.terminator {
            Terminator::Goto(target) => pending.push((*target, dropped)),
            Terminator::SwitchInt { targets, otherwise, .. } => {
                pending.extend(targets.iter().map(|(_, target)| (*target, dropped.clone())));
                pending.push((*otherwise, dropped));
            }
            Terminator::Call { resume, .. }
            | Terminator::CallIndirect { resume, .. }
            | Terminator::Yield { resume, .. } => {
                pending.push((*resume, dropped));
            }
            Terminator::Unreachable => {}
            Terminator::Return(_) => found.push(dropped),
        }
    }
    found
}

fn reachable_returns(body: &Body) -> usize {
    let returns = body.blocks.iter().filter(|block| matches!(block.terminator, Terminator::Return(_))).count();
    // Lowering leaves such a block behind each early exit, and nothing jumps to it.
    let dead = Terminator::Return(Operand::Constant(Constant::Unit));
    returns - body.blocks.iter().filter(|block| block.terminator == dead).count()
}

#[test]
fn many_exits_become_one_return_and_drop_each_local_in_one_place() {
    let source = |count| format!("fn f() -> Result<i64, string> {{ {} Result::Ok(1) }}", steps(count));
    let (lowered, shared) = lower_and_share(&source(40));
    assert_eq!(reachable_returns(&lowered), 41);
    assert_eq!(reachable_returns(&shared), 1);
    assert_eq!(drops_by_path(&lowered), drops_by_path(&shared));

    let grown = drops(&lower_and_share(&source(80)).1);
    assert!(grown <= 2 * drops(&shared), "{} drops for 40 lines, {grown} for 80", drops(&shared));
}

#[test]
fn exits_of_different_scopes_keep_their_order_of_drops() {
    let (lowered, shared) = lower_and_share(&format!(
        "fn f(stop: bool) -> Result<string, string> {{
            {}
            let outer = step(1)?;
            if stop {{
                let inner = step(2)?;
                let innermost = step(3)?;
                return Result::Ok(inner);
            }}
            let last = step(4)?;
            Result::Ok(outer)
        }}",
        steps(12)
    ));
    assert_eq!(reachable_returns(&shared), 1);
    assert_eq!(drops_by_path(&lowered), drops_by_path(&shared));
}

#[test]
fn a_shared_body_keeps_a_span_for_every_statement() {
    let (_, shared) = lower_and_share(&format!("fn f() -> Result<i64, string> {{ {} Result::Ok(1) }}", steps(20)));
    assert_eq!(shared.spans.len(), shared.blocks.len());
    for (block, spans) in shared.blocks.iter().zip(&shared.spans) {
        assert_eq!(block.statements.len(), spans.statements.len());
    }
}

#[test]
fn small_functions_and_single_exits_stay_as_they_were_lowered() {
    let (lowered, shared) = lower_and_share("fn f() -> Result<i64, string> { let a = step(1)?; Result::Ok(1) }");
    assert_eq!(lowered, shared);

    let owners: String = (0..40).map(|index| format!("let x{index} = \"owned\";\n")).collect();
    let (lowered, shared) = lower_and_share(&format!("fn f() {{ {owners} }}"));
    assert_eq!(lowered, shared);
}
