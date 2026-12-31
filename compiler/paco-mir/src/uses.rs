//! Which locals a statement or a terminator reads.

use crate::{Local, Operand, Place, Rvalue, Statement, Terminator};

/// The local whose own storage `place` is in, if it is in one.
pub(crate) fn storage(place: &Place) -> Option<Local> {
    match place {
        Place::Local(local) => Some(*local),
        Place::Field { base, .. } | Place::VariantField { base, .. } => storage(base),
        Place::Index { .. } | Place::Deref { .. } => None,
    }
}

/// Calls `read` with each local `statement` reads, or reaches its target
/// through. A `Drop` of a local is no use: it does nothing to one that owns no
/// value.
pub(crate) fn statement(statement: &Statement, read: &mut dyn FnMut(Local)) {
    match statement {
        Statement::Assign(target, value) => {
            assigned(target, read);
            rvalue(value, read);
        }
        Statement::Store { address, value, .. } => {
            operand(address, read);
            operand(value, read);
        }
        Statement::FreeBox { address, .. } => operand(address, read),
        Statement::Drop(Place::Local(_)) => {}
        Statement::Drop(dropped) => place(dropped, read),
        Statement::Forget(_) | Statement::StorageDead(_) => {}
    }
}

pub(crate) fn terminator(terminator: &Terminator, read: &mut dyn FnMut(Local)) {
    match terminator {
        Terminator::SwitchInt { discriminant, .. } => operand(discriminant, read),
        Terminator::Call { args, destination, .. } => {
            destination.iter().for_each(|place| assigned(place, read));
            args.iter().for_each(|arg| operand(arg, read));
        }
        Terminator::CallIndirect { callee, args, destination, .. } => {
            destination.iter().for_each(|place| assigned(place, read));
            args.iter().chain([callee]).for_each(|arg| operand(arg, read));
        }
        Terminator::Return(value) | Terminator::Yield { value, .. } => operand(value, read),
        Terminator::Goto(_) | Terminator::Unreachable => {}
    }
}

pub(crate) fn rvalue(rvalue: &Rvalue, read: &mut dyn FnMut(Local)) {
    match rvalue {
        Rvalue::Use(value)
        | Rvalue::UnaryOp(_, value)
        | Rvalue::Cast { operand: value, .. }
        | Rvalue::Load { address: value, .. } => operand(value, read),
        Rvalue::BinaryOp(_, left, right) => [left, right].into_iter().for_each(|value| operand(value, read)),
        Rvalue::Aggregate { fields: operands, .. }
        | Rvalue::Math(_, operands)
        | Rvalue::Generator { args: operands, .. } => operands.iter().for_each(|value| operand(value, read)),
        Rvalue::Clone(source) | Rvalue::Ref { place: source, .. } => place(source, read),
        Rvalue::Discriminant(source) | Rvalue::SliceLen(source) => place(source, read),
        Rvalue::Subslice { place: source, start, end } => {
            place(source, read);
            operand(start, read);
            operand(end, read);
        }
        Rvalue::Quote { splices, .. } => splices.iter().for_each(|(_, value)| operand(value, read)),
        Rvalue::RawAlloc { .. }
        | Rvalue::FuncAddr(_)
        | Rvalue::Vtable { .. }
        | Rvalue::StaticEnv(_)
        | Rvalue::DropGlue(_) => {}
    }
}

fn operand(operand: &Operand, read: &mut dyn FnMut(Local)) {
    if let Operand::Copy(source) | Operand::Move(source) = operand {
        place(source, read);
    }
}

fn place(source: &Place, read: &mut dyn FnMut(Local)) {
    match source {
        Place::Local(local) => read(*local),
        Place::Field { base, .. } | Place::VariantField { base, .. } => place(base, read),
        Place::Index { base, index } => {
            place(base, read);
            operand(index, read);
        }
        Place::Deref { address, .. } => operand(address, read),
    }
}

/// A local that is assigned whole needs nothing from before.
fn assigned(target: &Place, read: &mut dyn FnMut(Local)) {
    if !matches!(target, Place::Local(_)) {
        place(target, read);
    }
}
