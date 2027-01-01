//! Where a body can build its aggregates, so that code generation copies
//! fewer of them.

use std::collections::{BTreeSet, HashSet};

use paco_types::Type;

use crate::autodiff::place_type;
use crate::generator::{borrowed, is_aggregate};
use crate::uses::{self, storage};
use crate::{Body, Local, Operand, Place, Rvalue, Statement, Terminator, TypeLayouts};

/// What code generation may do in place for one body.
#[derive(Debug, Default)]
pub struct Placement {
    /// The writes of a whole aggregate local, by block and statement (one past
    /// the last for the terminator), that may fill it while the value is being
    /// computed: it holds nothing to drop, and the value reads nothing from it.
    pub in_place: HashSet<(usize, usize)>,
    /// The locals that may live where the caller wants the result.
    pub returned: HashSet<Local>,
    /// The locals something is written into a part of.
    patched: HashSet<Local>,
}

impl Placement {
    /// `needs_drop` says whether a type owns something.
    pub fn of(body: &Body, layouts: &TypeLayouts<'_>, needs_drop: impl Fn(&Type) -> bool) -> Self {
        let aggregate: Vec<bool> = body.locals.iter().map(|local| is_aggregate(&local.ty, layouts)).collect();
        if !aggregate.contains(&true) {
            return Self::default();
        }
        let owners: Vec<bool> = body.locals.iter().map(|local| needs_drop(&local.ty)).collect();
        let borrowed = borrowed(body, layouts);
        let held_in = held(body, &owners, |_| {});
        let mut candidates = returned(body, &aggregate);
        let mut placement = Self { patched: patched(body), ..Self::default() };
        for (block, held) in held_in.into_iter().enumerate() {
            let Some(mut held) = held else { continue };
            for (index, target, step) in steps(body, block) {
                if let Some(Place::Local(target)) = target
                    && aggregate[target.0 as usize]
                {
                    let local = target.0 as usize;
                    let settled =
                        if owners[local] { !held.has(*target) } else { !borrowed[local] || !held.has(*target) };
                    if settled && !step.reads(*target) {
                        placement.in_place.insert((block, index));
                    }
                    if candidates.contains(target) {
                        candidates.retain(|other| other == target || !held.has(*other));
                    }
                }
                step.apply(&owners, &mut held);
            }
        }
        placement.returned = candidates;
        placement
    }

    /// The local that owns nothing any more once `place`, a part of it, is
    /// moved out: its flag can say so, and the part's bytes can stay. The
    /// caller knows that nothing on the way to `place` has a `Drop` of its own.
    pub fn emptied(
        &self,
        body: &Body,
        place: &Place,
        layouts: &TypeLayouts<'_>,
        needs_drop: impl Fn(&Type) -> bool,
    ) -> Option<Local> {
        let mut part = place;
        loop {
            let (Place::VariantField { base, .. } | Place::Field { base, .. }) = part else {
                return storage(part).filter(|local| !self.patched.contains(local));
            };
            let (siblings, moved): (Vec<Type>, usize) = match (part, place_type(body, base, layouts)) {
                (Place::VariantField { variant, index, .. }, Type::Enum(name, args)) => {
                    let tag = layouts.enum_variant_index(&name, &args, variant);
                    let variants = layouts.enum_variants(&name, &args);
                    let (_, fields) = variants.into_iter().find(|(other, _)| *other == tag)?;
                    (fields.into_iter().map(|(ty, _)| ty).collect(), *index)
                }
                (Place::Field { field, .. }, Type::Tuple(items)) => (items, field.parse().ok()?),
                (Place::Field { field, .. }, Type::Struct(name, args)) => {
                    let fields = layouts.struct_field_list(&name, &args);
                    let moved = fields.iter().position(|(name, _)| name == field)?;
                    (fields.into_iter().map(|(_, ty)| ty).collect(), moved)
                }
                _ => return None,
            };
            if siblings.iter().enumerate().any(|(index, ty)| index != moved && needs_drop(ty)) {
                return None;
            }
            part = base;
        }
    }
}

fn patched(body: &Body) -> HashSet<Local> {
    (0..body.blocks.len())
        .flat_map(|block| steps(body, block))
        .filter_map(|(_, target, _)| target.filter(|target| !matches!(target, Place::Local(_))).and_then(storage))
        .collect()
}

/// The locals the body returns. Two of them can share the caller's slot only
/// if neither is written while the other holds a value, which the caller checks.
fn returned(body: &Body, aggregate: &[bool]) -> HashSet<Local> {
    if body.generator_params.is_some() || body.extern_c {
        return HashSet::new();
    }
    body.blocks
        .iter()
        .filter_map(|block| match &block.terminator {
            Terminator::Return(Operand::Move(Place::Local(local)) | Operand::Copy(Place::Local(local))) => Some(*local),
            _ => None,
        })
        .filter(|local| {
            let index = local.0 as usize;
            index >= body.param_count && aggregate[index] && body.locals[index].ty == body.return_ty
        })
        .collect()
}

#[derive(Clone, Copy)]
enum Step<'a> {
    Statement(&'a Statement),
    Terminator(&'a Terminator),
}

fn steps(body: &Body, block: usize) -> impl Iterator<Item = (usize, Option<&Place>, Step<'_>)> {
    let block = &body.blocks[block];
    let statements = block.statements.iter().enumerate().map(|(index, statement)| {
        let target = if let Statement::Assign(target, _) = statement { Some(target) } else { None };
        (index, target, Step::Statement(statement))
    });
    let last = (block.statements.len(), block.terminator.destination(), Step::Terminator(&block.terminator));
    statements.chain([last])
}

impl Step<'_> {
    fn reads(self, local: Local) -> bool {
        let mut reads = false;
        let mut read = |other| reads |= other == local;
        match self {
            Step::Statement(statement) => uses::statement(statement, &mut read),
            Step::Terminator(terminator) => uses::terminator(terminator, &mut read),
        }
        reads
    }

    /// Follows which locals may hold a value.
    fn apply(self, owners: &[bool], held: &mut Held) {
        let mut give_up = |operand: &Operand| {
            if let Operand::Move(Place::Local(local)) = operand
                && owners[local.0 as usize]
            {
                held.set(*local, false);
            }
        };
        let target = match self {
            Step::Statement(Statement::Assign(target, value)) => {
                match value {
                    Rvalue::Use(operand) => give_up(operand),
                    Rvalue::Aggregate { fields, .. } => fields.iter().for_each(give_up),
                    // A write through the address is not followed.
                    Rvalue::Ref { place, .. } => storage(place).into_iter().for_each(|local| held.set(local, true)),
                    _ => {}
                }
                Some(target)
            }
            Step::Statement(Statement::Store { value, .. }) => {
                give_up(value);
                None
            }
            Step::Statement(Statement::Drop(Place::Local(local)) | Statement::Forget(Place::Local(local))) => {
                if owners[local.0 as usize] {
                    held.set(*local, false);
                }
                None
            }
            Step::Statement(_) => None,
            Step::Terminator(Terminator::Call { args, destination, .. })
            | Step::Terminator(Terminator::CallIndirect { args, destination, .. }) => {
                args.iter().for_each(give_up);
                destination.as_ref()
            }
            Step::Terminator(_) => None,
        };
        if let Some(local) = target.and_then(storage) {
            held.set(local, true);
        }
    }
}

/// A set of locals.
#[derive(Clone, PartialEq)]
struct Held(Vec<u64>);

impl Held {
    fn has(&self, local: Local) -> bool {
        self.0[local.0 as usize / 64] >> (local.0 % 64) & 1 == 1
    }

    fn set(&mut self, local: Local, held: bool) {
        let bit = 1 << (local.0 % 64);
        let word = &mut self.0[local.0 as usize / 64];
        *word = if held { *word | bit } else { *word & !bit };
    }

    fn add(&mut self, other: &Held) -> bool {
        let mut changed = false;
        for (word, other) in self.0.iter_mut().zip(&other.0) {
            changed |= *word | other != *word;
            *word |= other;
        }
        changed
    }
}

/// The locals that may hold a value where each block starts; `None` for a
/// block nothing reaches. `visit` gets each block it looks at.
fn held(body: &Body, owners: &[bool], mut visit: impl FnMut(usize)) -> Vec<Option<Held>> {
    let mut entry = Held(vec![0; body.locals.len().div_ceil(64)]);
    // A generator's own parameters are the locals after those of its resume function.
    let params = body.param_count + body.generator_params.unwrap_or(0);
    (0..params).for_each(|param| entry.set(Local(param as u32), true));
    let mut held_in: Vec<Option<Held>> = vec![None; body.blocks.len()];
    held_in[0] = Some(entry);
    // The first block goes first: a join waits for its branches, and what follows it is read once.
    let mut pending = BTreeSet::from([0]);
    while let Some(block) = pending.pop_first() {
        visit(block);
        let mut held = held_in[block].clone().expect("only reached blocks are pending");
        for (_, _, step) in steps(body, block) {
            step.apply(owners, &mut held);
        }
        for next in body.blocks[block].terminator.successors() {
            let next = next.0 as usize;
            let changed = match &mut held_in[next] {
                Some(known) => known.add(&held),
                unknown => {
                    *unknown = Some(held.clone());
                    true
                }
            };
            if changed {
                pending.insert(next);
            }
        }
    }
    held_in
}

#[cfg(test)]
mod tests {
    use paco_span::{FileId, Span};
    use paco_types::IntWidth;

    use super::*;
    use crate::{BasicBlock, BasicBlockId, Constant, LocalDecl, Profile};

    #[test]
    fn a_long_row_of_branches_is_read_once() {
        const BRANCHES: usize = 2_000;
        let int = |value| Operand::Constant(Constant::Int(value, IntWidth::I64));
        let block = |statements, terminator| BasicBlock { statements, terminator };
        let goto = |index: usize| BasicBlockId(index as u32);
        // Each `if` fills one local in one branch and another in the other one.
        let mut blocks = Vec::new();
        for branch in 0..BRANCHES {
            let (first, join) = (3 * branch, 3 * branch + 3);
            blocks.push(block(
                vec![],
                Terminator::SwitchInt {
                    discriminant: int(1),
                    targets: vec![(1, goto(first + 1))],
                    otherwise: goto(first + 2),
                },
            ));
            for side in 0..2 {
                let local = Place::Local(Local((2 * branch + side) as u32));
                blocks.push(block(vec![Statement::Assign(local, Rvalue::Use(int(0)))], Terminator::Goto(goto(join))));
            }
        }
        blocks.push(block(vec![], Terminator::Return(int(0))));
        let i64 = Type::Int(IntWidth::I64);
        let body = Body {
            locals: vec![LocalDecl { name: None, ty: i64.clone(), mutable: true }; 2 * BRANCHES],
            blocks,
            profile: Profile::Debug,
            param_count: 0,
            return_ty: i64,
            extern_c: false,
            span: Span::new(FileId::ROOT, 0, 0),
            generator_params: None,
            signature: None,
            spans: Vec::new(),
        };

        let mut visits = 0;
        let held_in = held(&body, &vec![false; body.locals.len()], |_| visits += 1);

        assert_eq!(visits, body.blocks.len());
        let last = held_in.last().and_then(Option::as_ref).expect("the last block is reached");
        assert!((0..body.locals.len()).all(|local| last.has(Local(local as u32))));
    }
}
