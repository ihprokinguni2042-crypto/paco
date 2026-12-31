//! Where a suspended generator (`iter fn`, spec §8) keeps its state.
//!
//! Calling an `iter fn` allocates one block: the address of its resume
//! function, the state, and what the body needs after a `yield`. The resume
//! function takes the block and the address to write the next item to, and
//! returns whether it wrote one. A null address means that the generator is
//! being dropped: the function drops what the block owns and returns.

use std::collections::HashMap;

use paco_types::Type;

use crate::layout::align_up;
use crate::uses::{self, storage};
use crate::{BasicBlockId, Body, Operand, Place, Rvalue, Statement, Terminator, TypeLayouts, is_view};

/// The resume function's address, at the start of the block.
pub const RESUME_OFFSET: i32 = 0;
/// An `i64`: 0 before the first `next`, `n` when suspended at the resume
/// point `n - 1`, [`FINISHED`] while the body runs and after it ended.
pub const STATE_OFFSET: i32 = 8;
pub const FINISHED: i64 = -1;
const FLAGS_OFFSET: u64 = 16;

/// The resume function's own parameters: the block and the item's address.
/// The `iter fn`'s parameters are the locals after them.
pub const RESUME_PARAMS: usize = 2;

/// The layout of one `iter fn`'s block.
pub struct GeneratorFrame {
    pub size: u64,
    pub align: u64,
    /// The offset of each local kept in the block, by local.
    pub locals: Vec<Option<u64>>,
    /// The offset of the byte that says whether a kept local owns a value.
    pub flags: Vec<Option<u64>>,
    /// The offset of each [`Rvalue::RawAlloc`] that may outlive a `yield`, by
    /// block and statement.
    pub buffers: HashMap<(usize, usize), u64>,
    /// Where the body goes on after each `yield`.
    pub resume_points: Vec<BasicBlockId>,
}

impl GeneratorFrame {
    /// The state of a generator suspended with `resume` to go on at.
    pub fn state_of(&self, resume: BasicBlockId) -> i64 {
        let point = self.resume_points.iter().position(|point| *point == resume);
        point.expect("every `yield` has a resume point") as i64 + 1
    }

    /// Lays out the block of `body`, a resume function. `needs_drop` says
    /// whether a type owns something.
    pub fn of(body: &Body, layouts: &TypeLayouts<'_>, needs_drop: impl Fn(&Type) -> bool) -> Self {
        let owners: Vec<bool> = body.locals.iter().map(|local| needs_drop(&local.ty)).collect();
        let flow = Flow::of(body, layouts, &owners);
        let resume_points = body.blocks.iter().filter_map(|block| match &block.terminator {
            Terminator::Yield { resume, .. } => Some(*resume),
            _ => None,
        });
        let kept = |local: usize| {
            let is_unit = matches!(body.locals[local].ty, Type::Unit | Type::Never);
            let is_param = (RESUME_PARAMS..RESUME_PARAMS + body.generator_params.unwrap_or(0)).contains(&local);
            !is_unit && (is_param || flow.kept[local])
        };

        let mut flag_offset = FLAGS_OFFSET;
        let flags: Vec<Option<u64>> = (0..body.locals.len())
            .map(|local| {
                (owners[local] && kept(local)).then(|| {
                    flag_offset += 1;
                    flag_offset - 1
                })
            })
            .collect();
        let mut size = flag_offset;
        let mut align = 8;
        // The byte `aligned` of the new part is the one at a multiple of `to`.
        let mut place = |bytes: u64, to: u64, aligned: u64| {
            let offset = align_up(size + aligned, to.max(1)) - aligned;
            size = offset + bytes;
            align = align.max(to);
            offset
        };
        let mut locals = vec![None; body.locals.len()];
        for (local, offset) in locals.iter_mut().enumerate() {
            if kept(local) {
                let (bytes, align) = layouts.size_align(&body.locals[local].ty);
                *offset = Some(place(bytes, align, 0));
            }
        }
        let mut buffers = HashMap::new();
        for (block, data) in body.blocks.iter().enumerate() {
            for (index, statement) in data.statements.iter().enumerate() {
                if let Statement::Assign(_, Rvalue::RawAlloc { size, align, offset }) = statement
                    && flow.yields_after[block]
                {
                    buffers.insert((block, index), place(*size, *align, *offset));
                }
            }
        }
        Self { size, align, locals, flags, buffers, resume_points: resume_points.collect() }
    }
}

/// Which locals the body may still need when it resumes.
struct Flow {
    kept: Vec<bool>,
    /// Whether a `yield` may run after each block started.
    yields_after: Vec<bool>,
}

type Set = Vec<bool>;

impl Flow {
    fn of(body: &Body, layouts: &TypeLayouts<'_>, owners: &[bool]) -> Self {
        let blocks = body.blocks.len();
        let empty = vec![false; body.locals.len()];

        let mut live_in: Vec<Set> = vec![empty.clone(); blocks];
        let mut yields_after = vec![false; blocks];
        until_stable(|| {
            let mut changed = false;
            for (index, block) in body.blocks.iter().enumerate().rev() {
                let mut live = empty.clone();
                let mut yields = matches!(block.terminator, Terminator::Yield { .. });
                for next in block.terminator.successors() {
                    union(&mut live, &live_in[next.0 as usize]);
                    yields |= yields_after[next.0 as usize];
                }
                terminator_uses(&block.terminator, &mut live);
                for statement in block.statements.iter().rev() {
                    statement_uses(statement, &mut live);
                }
                changed |= union(&mut live_in[index], &live) | (yields != yields_after[index]);
                yields_after[index] = yields;
            }
            changed
        });

        // What may hold a value: a borrowed local for as long as the body
        // runs, since the borrow can be anywhere, and an owner until it gives
        // the value up.
        let borrowed = borrowed(body, layouts);
        let mut held_in: Vec<Set> = vec![empty.clone(); blocks];
        held_in[0][RESUME_PARAMS..][..body.generator_params.unwrap_or(0)].fill(true);
        let mut reached = vec![false; blocks];
        reached[0] = true;
        let mut kept = empty.clone();
        until_stable(|| {
            let mut changed = false;
            for (index, block) in body.blocks.iter().enumerate() {
                if !reached[index] {
                    continue;
                }
                let mut held = held_in[index].clone();
                for statement in &block.statements {
                    statement_holds(statement, owners, &mut held);
                }
                terminator_holds(&block.terminator, owners, &mut held);
                if let Terminator::Yield { resume, .. } = &block.terminator {
                    let live = &live_in[resume.0 as usize];
                    for local in 0..held.len() {
                        kept[local] |= live[local] || (held[local] && (borrowed[local] || owners[local]));
                    }
                }
                for next in block.terminator.successors() {
                    let next = next.0 as usize;
                    changed |= union(&mut held_in[next], &held) | !reached[next];
                    reached[next] = true;
                }
            }
            changed
        });
        Self { kept, yields_after }
    }
}

fn until_stable(mut step: impl FnMut() -> bool) {
    while step() {}
}

/// Adds `from` to `into`, and says whether that changed it.
fn union(into: &mut Set, from: &Set) -> bool {
    let mut changed = false;
    for (into, from) in into.iter_mut().zip(from) {
        changed |= *from && !*into;
        *into |= *from;
    }
    changed
}

fn statement_uses(statement: &Statement, live: &mut Set) {
    if let Statement::Assign(Place::Local(local), _) = statement {
        live[local.0 as usize] = false;
    }
    uses::statement(statement, &mut |local| live[local.0 as usize] = true);
}

fn terminator_uses(terminator: &Terminator, live: &mut Set) {
    if let Some(Place::Local(local)) = terminator.destination() {
        live[local.0 as usize] = false;
    }
    uses::terminator(terminator, &mut |local| live[local.0 as usize] = true);
}

fn hold(place: &Place, held: &mut Set) {
    if let Some(local) = storage(place) {
        held[local.0 as usize] = true;
    }
}

fn give_up(operand: &Operand, owners: &[bool], held: &mut Set) {
    if let Operand::Move(Place::Local(local)) = operand
        && owners[local.0 as usize]
    {
        held[local.0 as usize] = false;
    }
}

/// Only what certainly leaves a local without a value takes it out of `held`.
fn statement_holds(statement: &Statement, owners: &[bool], held: &mut Set) {
    match statement {
        Statement::Assign(place, rvalue) => {
            match rvalue {
                Rvalue::Use(operand) => give_up(operand, owners, held),
                Rvalue::Aggregate { fields, .. } => fields.iter().for_each(|field| give_up(field, owners, held)),
                _ => {}
            }
            hold(place, held);
        }
        Statement::Store { value, .. } => give_up(value, owners, held),
        Statement::Drop(Place::Local(local)) | Statement::Forget(Place::Local(local)) if owners[local.0 as usize] => {
            held[local.0 as usize] = false;
        }
        _ => {}
    }
}

fn terminator_holds(terminator: &Terminator, owners: &[bool], held: &mut Set) {
    match terminator {
        Terminator::Call { destination: Some(place), .. }
        | Terminator::CallIndirect { destination: Some(place), .. } => hold(place, held),
        Terminator::Yield { value, .. } => give_up(value, owners, held),
        _ => {}
    }
}

/// The locals whose address the body takes.
pub(crate) fn borrowed(body: &Body, layouts: &TypeLayouts<'_>) -> Set {
    let mut borrowed = vec![false; body.locals.len()];
    let mut borrow = |place: &Place| {
        let Some(local) = storage(place) else { return };
        let ty = &body.locals[local.0 as usize].ty;
        // A field reached through a borrow is not in the local that holds it.
        let behind = matches!(ty, Type::Borrow { .. } | Type::RawPointer { .. }) && !is_view(ty);
        if matches!(place, Place::Local(_)) || !behind {
            borrowed[local.0 as usize] = true;
        }
    };
    for block in &body.blocks {
        for statement in &block.statements {
            if let Statement::Assign(_, Rvalue::Ref { place, .. }) = statement {
                borrow(place);
            }
        }
        // An aggregate passed to a `&T` parameter is passed by its address.
        if let Terminator::Call { args, .. } | Terminator::CallIndirect { args, .. } = &block.terminator {
            for arg in args {
                if let Operand::Copy(place) = arg
                    && storage(place).is_some_and(|local| is_aggregate(&body.locals[local.0 as usize].ty, layouts))
                {
                    borrow(place);
                }
            }
        }
    }
    borrowed
}

pub(crate) fn is_aggregate(ty: &Type, layouts: &TypeLayouts<'_>) -> bool {
    match ty {
        Type::Struct(name, _) => layouts.has_struct(name),
        Type::Enum(..) | Type::Tuple(_) | Type::Array(_) | Type::Slice(_) | Type::String => true,
        ty => is_view(ty),
    }
}
