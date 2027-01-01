//! Writes a value where it ends up instead of in a temporary.
//!
//! Lowering computes most expressions into a local of their own, and a `let`
//! or an assignment then moves that local into the variable. For a scalar the
//! move is free; an aggregate is copied.

use crate::uses;
use crate::{BasicBlock, BasicBlockId, Body, Local, Operand, Place, Rvalue, Statement, Terminator};

/// Rewrites each `t = value; x = move t` to `x = value`, and each `t = move x;
/// return t` to `return x`, where nothing else uses `t`. Runs once, right
/// before code generation: a call and its result's move are in different
/// blocks, but nothing runs between the two.
pub fn forward_moves(bodies: &mut [(String, Body)]) {
    for (_, body) in bodies {
        forward_body_moves(body);
    }
}

fn forward_body_moves(body: &mut Body) {
    let mut uses = Uses::of(body);
    for block in 0..body.blocks.len() {
        let mut index = 0;
        while index < body.blocks[block].statements.len() {
            if let Statement::Assign(Place::Local(from), value) = &body.blocks[block].statements[index]
                // Codegen writes a `Load` without taking ownership.
                && !matches!(value, Rvalue::Load { .. })
                && let Some(to) = moved_on(body, &uses, *from, block, index + 1)
            {
                uses.gone[from.0 as usize] = true;
                let Statement::Assign(target, _) = &mut body.blocks[block].statements[index] else { unreachable!() };
                *target = Place::Local(to);
                remove(body, block, index + 1);
            } else {
                index += 1;
            }
        }
        while let Some(Place::Local(from)) = body.blocks[block].terminator.destination()
            && let [BasicBlockId(resume)] = body.blocks[block].terminator.successors()[..]
            && uses.entries[resume as usize] == 1
            && let Some(to) = moved_on(body, &uses, *from, resume as usize, 0)
        {
            uses.gone[from.0 as usize] = true;
            if let Terminator::Call { destination, .. } | Terminator::CallIndirect { destination, .. } =
                &mut body.blocks[block].terminator
            {
                *destination = Some(Place::Local(to));
            }
            remove(body, resume as usize, 0);
        }
        return_directly(body, &mut uses, block);
    }
    if uses.gone.contains(&true) {
        remove_drops(body, &uses.gone);
    }
}

/// Returns the variable itself where `block` moves it to a temporary, drops
/// what goes out of scope and returns the temporary.
fn return_directly(body: &mut Body, uses: &mut Uses, block: usize) {
    let BasicBlock { statements, terminator: Terminator::Return(Operand::Move(Place::Local(result))) } =
        &body.blocks[block]
    else {
        return;
    };
    let drops = |statement: &Statement| matches!(statement, Statement::Drop(Place::Local(_)));
    let Some(index) = statements.iter().rposition(|statement| !drops(statement)) else { return };
    let Statement::Assign(Place::Local(target), Rvalue::Use(value)) = &statements[index] else { return };
    let (Operand::Move(Place::Local(from)) | Operand::Copy(Place::Local(from))) = value else { return };
    if target != result || !uses.only_passes(body, *target, *from) {
        return;
    }
    let (value, from) = (value.clone(), *from);
    uses.gone[result.0 as usize] = true;
    // It held nothing there; now it holds what is returned.
    let done: Vec<usize> = (index + 1..statements.len())
        .filter(|at| matches!(statements[*at], Statement::Drop(Place::Local(local)) if local == from))
        .collect();
    done.into_iter().rev().chain([index]).for_each(|at| remove(body, block, at));
    body.blocks[block].terminator = Terminator::Return(value);
}

/// How often each local is read or written, and each block entered.
struct Uses {
    reads: Vec<u32>,
    writes: Vec<u32>,
    entries: Vec<u32>,
    /// The temporaries that no longer hold anything.
    gone: Vec<bool>,
}

impl Uses {
    fn of(body: &Body) -> Self {
        let mut reads = vec![0; body.locals.len()];
        let mut writes = vec![0; body.locals.len()];
        let mut entries = vec![0; body.blocks.len()];
        entries[0] = 1;
        writes[..body.param_count].fill(1);
        for block in &body.blocks {
            let mut read = |local: Local| reads[local.0 as usize] += 1;
            for statement in &block.statements {
                uses::statement(statement, &mut read);
                match statement {
                    Statement::Assign(Place::Local(local), _) => writes[local.0 as usize] += 1,
                    Statement::Forget(Place::Local(local)) => read(*local),
                    _ => {}
                }
            }
            uses::terminator(&block.terminator, &mut read);
            if let Some(Place::Local(local)) = block.terminator.destination() {
                writes[local.0 as usize] += 1;
            }
            block.terminator.successors().iter().for_each(|next| entries[next.0 as usize] += 1);
        }
        Self { reads, writes, entries, gone: vec![false; body.locals.len()] }
    }

    /// Whether `temporary` is written and read once, and could be `other`.
    fn only_passes(&self, body: &Body, temporary: Local, other: Local) -> bool {
        let index = temporary.0 as usize;
        let same = body.locals[index].ty == body.locals[other.0 as usize].ty;
        temporary != other && same && self.reads[index] == 1 && self.writes[index] == 1
    }
}

/// The local the statement at `index` moves `from` to, if that is all that
/// ever happens to `from` after it is written.
fn moved_on(body: &Body, uses: &Uses, from: Local, block: usize, index: usize) -> Option<Local> {
    let Some(Statement::Assign(Place::Local(to), Rvalue::Use(Operand::Move(Place::Local(moved))))) =
        body.blocks[block].statements.get(index)
    else {
        return None;
    };
    (*moved == from && uses.only_passes(body, from, *to)).then_some(*to)
}

fn remove(body: &mut Body, block: usize, index: usize) {
    body.blocks[block].statements.remove(index);
    if let Some(spans) = body.spans.get_mut(block)
        && index < spans.statements.len()
    {
        spans.statements.remove(index);
    }
}

fn remove_drops(body: &mut Body, gone: &[bool]) {
    let kept = |statement: &Statement| !matches!(statement, Statement::Drop(Place::Local(local)) | Statement::StorageDead(local) if gone[local.0 as usize]);
    for (index, block) in body.blocks.iter_mut().enumerate() {
        if let Some(spans) = body.spans.get_mut(index)
            && spans.statements.len() == block.statements.len()
        {
            let mut statements = block.statements.iter();
            spans.statements.retain(|_| kept(statements.next().expect("as many as the spans")));
        }
        block.statements.retain(kept);
    }
}
