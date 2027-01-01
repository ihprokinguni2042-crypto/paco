use paco_mir::{Body, Operand, Place, Rvalue, Statement, Terminator};

use crate::share_exits::lower_and;

fn forwarded(source: &str) -> (Body, Body) {
    lower_and(source, |bodies, _| paco_mir::forward_moves(bodies))
}

/// The moves of one whole local to another.
fn moves(body: &Body) -> usize {
    let statements = body.blocks.iter().flat_map(|block| &block.statements);
    let between_locals = |statement: &&Statement| {
        matches!(statement, Statement::Assign(Place::Local(_), Rvalue::Use(Operand::Move(Place::Local(_)))))
    };
    statements.filter(between_locals).count()
}

fn name_of_call_target<'a>(body: &'a Body, callee: &str) -> Option<&'a str> {
    let target = body.blocks.iter().find_map(|block| match &block.terminator {
        Terminator::Call { target, destination: Some(Place::Local(local)), .. } if target.0 == callee => Some(*local),
        _ => None,
    })?;
    body.locals[target.0 as usize].name.as_deref()
}

#[test]
fn a_call_writes_the_variable_it_is_assigned_to() {
    let (lowered, forwarded) = forwarded(
        "struct Pair { a: string, b: i64 }
        fn made(n: i64) -> Pair { Pair { a: \"a\", b: n } }
        fn f() -> i64 { let pair = made(1); pair.b }",
    );
    assert!(moves(&forwarded) < moves(&lowered), "{lowered:?}");
    assert_eq!(name_of_call_target(&forwarded, "made"), Some("pair"));
}

#[test]
fn a_temporary_something_else_reads_stays() {
    let source = "struct Pair { a: string, b: i64 }
        fn f(pair: Pair) -> Pair { let first = pair; let n = first.b; let second = first; second }";
    let (_, forwarded) = forwarded(source);
    let read = forwarded.blocks.iter().flat_map(|block| &block.statements).any(|statement| {
        let Statement::Assign(_, Rvalue::Use(Operand::Copy(Place::Field { base, .. }) | Operand::Move(Place::Field { base, .. }))) =
            statement
        else {
            return false;
        };
        matches!(base.as_ref(), Place::Local(local) if forwarded.locals[local.0 as usize].name.as_deref() == Some("first"))
    });
    assert!(read, "{forwarded:?}");
}

#[test]
fn every_statement_keeps_its_span() {
    let (lowered, forwarded) = forwarded(
        "struct Pair { a: string, b: i64 }
        fn made(n: i64) -> Pair { Pair { a: \"a\", b: n } }
        fn f() { let one = made(1); let two = made(2); }",
    );
    assert_ne!(lowered, forwarded);
    for (block, spans) in forwarded.blocks.iter().zip(&forwarded.spans) {
        assert_eq!(block.statements.len(), spans.statements.len());
    }
}
