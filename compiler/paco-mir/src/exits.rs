//! Lets the exits of a function share the drops they have in common.
//!
//! Lowering ends every `return`, `?` and body tail with the drops of all the
//! locals in scope, and code generation follows each `Return` with a check of
//! every local that may still own a value. Emitted per exit, both make a
//! function whose every line can exit, like a run of `let x = f()?;`, grow with
//! the square of its length. [`share_exits`] leaves one `Return` and one copy
//! of each run of drops that several exits end with.

use std::collections::{HashMap, HashSet};

use paco_types::Type;

use crate::glue::{MAX_REGISTER_OWNERS, owning_types, user_drop_fns};
use crate::{
    BasicBlock, BasicBlockId, BlockSpans, Body, Constant, Local, LocalDecl, Operand, Place, Rvalue, Statement,
    Terminator, TypeLayouts,
};

/// Rewrites every body with several exits and more than
/// [`MAX_REGISTER_OWNERS`] locals to drop. A smaller one repeats few drops, and
/// runs faster when LLVM can specialise them for each exit. Runs once, right
/// before code generation. No drop changes its place in the order.
pub fn share_exits(bodies: &mut [(String, Body)], layouts: &TypeLayouts<'_>) {
    let user_drops = user_drop_fns(bodies.iter().map(|(name, body)| (name.as_str(), body)), layouts);
    let owning: HashSet<Type> =
        owning_types(bodies.iter().map(|(_, body)| body), layouts, &user_drops).into_iter().collect();
    for (_, body) in bodies {
        if body.locals.iter().filter(|local| owning.contains(&local.ty)).count() > MAX_REGISTER_OWNERS {
            share_body_exits(body);
        }
    }
}

/// A run of drops that ends in the return: `local`'s, then those of `then`.
struct Tail {
    local: Local,
    then: Option<usize>,
    exits: usize,
}

fn share_body_exits(body: &mut Body) {
    let exits = exits(body);
    if exits.len() < 2 {
        return;
    }

    let mut tails: Vec<Tail> = Vec::new();
    let mut known: HashMap<(Local, Option<usize>), usize> = HashMap::new();
    let longest: Vec<Option<usize>> = exits
        .iter()
        .map(|&exit| {
            let mut then = None;
            for local in trailing_drops(&body.blocks[exit]) {
                let tail = *known.entry((local, then)).or_insert_with(|| {
                    tails.push(Tail { local, then, exits: 0 });
                    tails.len() - 1
                });
                tails[tail].exits += 1;
                then = Some(tail);
            }
            then
        })
        .collect();

    // Declared last, so that a panic in a shared drop finds the result where
    // it was before: the first local the unwinding frame drops.
    let result = (body.return_ty != Type::Unit).then(|| {
        body.locals.push(LocalDecl { name: None, ty: body.return_ty.clone(), mutable: false });
        Place::Local(Local(body.locals.len() as u32 - 1))
    });
    let returned = result.clone().map_or(Operand::Constant(Constant::Unit), Operand::Move);
    let return_block = push_block(body, Vec::new(), Terminator::Return(returned));

    // A tail is pushed after the one it continues with.
    let mut blocks: Vec<Option<BasicBlockId>> = Vec::with_capacity(tails.len());
    for tail in &tails {
        let block = (tail.exits > 1).then(|| {
            let then = tail.then.map_or(return_block, |then| blocks[then].expect("at least as many exits share it"));
            push_block(body, vec![Statement::Drop(Place::Local(tail.local))], Terminator::Goto(then))
        });
        blocks.push(block);
    }

    for (exit, longest) in exits.into_iter().zip(longest) {
        let mut own = 0;
        let mut tail = longest;
        while let Some(index) = tail
            && blocks[index].is_none()
        {
            own += 1;
            tail = tails[index].then;
        }
        let target = tail.map_or(return_block, |index| blocks[index].expect("the loop stops at a shared tail"));
        leave_through(body, exit, own, target, result.as_ref());
    }
}

/// The reachable blocks that return.
fn exits(body: &Body) -> Vec<usize> {
    let reached = body.reached();
    (0..body.blocks.len())
        .filter(|&index| reached[index] && matches!(body.blocks[index].terminator, Terminator::Return(_)))
        .collect()
}

/// The locals `block` ends by dropping, last one first.
fn trailing_drops(block: &BasicBlock) -> impl Iterator<Item = Local> + '_ {
    block.statements.iter().rev().map_while(|statement| match statement {
        Statement::Drop(Place::Local(local)) => Some(*local),
        _ => None,
    })
}

fn push_block(body: &mut Body, statements: Vec<Statement>, terminator: Terminator) -> BasicBlockId {
    if !body.spans.is_empty() {
        body.spans.push(BlockSpans { statements: vec![body.span; statements.len()], terminator: Some(body.span) });
    }
    body.blocks.push(BasicBlock { statements, terminator });
    BasicBlockId(body.blocks.len() as u32 - 1)
}

/// Makes `exit` store what it returns in `result`, run the first `own` of its
/// drops and go on to `target` for the others.
fn leave_through(body: &mut Body, exit: usize, own: usize, target: BasicBlockId, result: Option<&Place>) {
    let span = body.terminator_span(exit);
    let block = &mut body.blocks[exit];
    let first_drop = block.statements.len() - trailing_drops(block).count();
    let returned = std::mem::replace(&mut block.terminator, Terminator::Goto(target));
    block.statements.truncate(first_drop + own);
    let store = match (result, returned) {
        (Some(result), Terminator::Return(value)) => Some(Statement::Assign(result.clone(), Rvalue::Use(value))),
        _ => None,
    };
    let stores = store.is_some();
    block.statements.splice(first_drop..first_drop, store);
    if let Some(spans) = body.spans.get_mut(exit) {
        spans.statements.truncate(first_drop + own);
        spans.statements.splice(first_drop..first_drop, stores.then_some(span));
    }
}
