//! Function values (spec §3, "Closures"). Each is a pointer to an environment
//! `[thunk, drop_fn, captures...]`, preceded by its reference count: a stack
//! slot for a closure that borrows, one heap block for a `move` closure or a
//! scope's task and a static for a `fn` item. The count of the first and the last is `-1`, which
//! drop and clone glue leave alone.

use paco_types::{CaptureMode, ScopeRole};

use super::*;
use crate::layout::ALLOCATOR_ALIGN;

/// A local of an enclosing function that a body refers to.
#[derive(Clone)]
pub(super) struct Captured {
    pub(super) place: Place,
    pub(super) ty: Type,
    pub(super) name: Option<String>,
}

/// A captured local's slot in a closure environment.
struct Slot {
    id: LocalId,
    outer: Captured,
    /// The slot holds the outer local's address, not a value.
    by_ref: bool,
    offset: i64,
}

/// Where an environment's captures start, after `thunk` and `drop_fn`.
const CAPTURES_OFFSET: i64 = 16;
/// The reference count's size, just before the environment.
const COUNT_SIZE: i64 = 8;

const I64: Type = Type::Int(IntWidth::I64);

fn int(value: i64) -> Operand {
    Operand::Constant(Constant::Int(value, IntWidth::I64))
}

fn copy(local: Local) -> Operand {
    Operand::Copy(Place::Local(local))
}

fn at(address: Local, ty: Type) -> Place {
    Place::Deref { address: Box::new(copy(address)), ty }
}

impl Lowerer<'_> {
    pub(super) fn lower_closure(
        &mut self,
        expr: &Expr,
        params: &[ClosureParam],
        body: &Expr,
        is_move: bool,
    ) -> Operand {
        let closure_ty = self.type_of(expr);
        let Type::Fn(param_tys, ret, ..) = &closure_ty else {
            panic!("closure should type-check to a function type, found {closure_ty:?}")
        };
        // A scope's task outlives the block that writes it.
        let is_move = is_move || self.typed.scope_roles().get(expr) == Some(&ScopeRole::Task);
        let (slots, dims_offset) = self.environment_slots(expr);
        let dims = self.dimension_captures();
        let thunk_name = fresh_thunk_name("closure");
        let thunk = self.outline_closure(params, param_tys, ret, body, &slots, dims_offset, &dims);
        self.outlined.push((thunk_name.clone(), thunk));

        let size = COUNT_SIZE + dims_offset + dims.len() as i64 * 8;
        let captured = slots.iter().filter(|slot| !slot.by_ref).map(|slot| self.layouts.align_of(&slot.outer.ty));
        let align = captured.max().unwrap_or(1).max(8);
        let header = if is_move {
            // Zeroed, so that writing a capture has no old value to drop.
            let block = if align > ALLOCATOR_ALIGN {
                let args = vec![int(1), int(size), int(align as i64), int(COUNT_SIZE)];
                self.emit_call(CallTarget("paco_calloc_aligned".to_string()), args, I64)
            } else {
                self.emit_call(CallTarget("paco_calloc".to_string()), vec![int(1), int(size)], I64)
            };
            let (Operand::Copy(Place::Local(header)) | Operand::Move(Place::Local(header))) = block else {
                unreachable!("`paco_calloc` returns a value")
            };
            header
        } else {
            let buffer = self.declare_local(None, I64, false);
            let storage = Rvalue::RawAlloc { size: size as u64, align, offset: COUNT_SIZE as u64 };
            self.push(Statement::Assign(Place::Local(buffer), storage));
            buffer
        };
        let env = self.offset_address(header, COUNT_SIZE);
        self.push(Statement::Assign(at(header, I64), Rvalue::Use(int(if is_move { 1 } else { -1 }))));
        self.push(Statement::Assign(at(env, I64), Rvalue::FuncAddr(thunk_name)));
        let drop_slot = self.offset_address(env, 8);
        let owned: Vec<&Slot> = slots.iter().filter(|slot| !slot.by_ref && !self.is_copy(&slot.outer.ty)).collect();
        if owned.is_empty() {
            self.push(Statement::Assign(at(drop_slot, I64), Rvalue::Use(int(0))));
        } else {
            let drop_name = fresh_thunk_name("drop");
            self.outlined.push((drop_name.clone(), outline_env_drop(&owned, self.profile, self.span)));
            self.push(Statement::Assign(at(drop_slot, I64), Rvalue::FuncAddr(drop_name)));
        }
        for slot in &slots {
            let address = self.offset_address(env, slot.offset);
            let place = slot.outer.place.clone();
            if slot.by_ref {
                self.push(Statement::Assign(at(address, I64), Rvalue::Ref { mutable: true, place }));
            } else {
                let value = if self.is_copy(&slot.outer.ty) { Operand::Copy(place) } else { Operand::Move(place) };
                self.push(Statement::Assign(at(address, slot.outer.ty.clone()), Rvalue::Use(value)));
            }
        }
        self.store_dimension_captures(env, dims_offset, &dims);
        let closure = self.declare_local(None, closure_ty.clone(), false);
        self.push(Statement::Assign(Place::Local(closure), Rvalue::Use(copy(env))));
        Operand::Move(Place::Local(closure))
    }

    /// Where the environment of `closure` keeps each capture, and where the
    /// captures end.
    fn environment_slots(&self, closure: &Expr) -> (Vec<Slot>, i64) {
        let captures = self.typed.captures().get(closure).cloned().unwrap_or_default();
        let mut offset = CAPTURES_OFFSET;
        let mut slots = Vec::with_capacity(captures.len());
        for (id, mode) in captures {
            let Some(outer) = self.resolve(id) else { continue };
            let unit = matches!(outer.ty, Type::Unit | Type::Never);
            let by_ref = !unit && matches!(mode, CaptureMode::Ref | CaptureMode::RefMut);
            let (size, align) = match (by_ref, unit) {
                (true, _) => (8, 8),
                (_, true) => (0, 1),
                _ => (self.layouts.size_of(&outer.ty) as i64, self.layouts.align_of(&outer.ty).max(1) as i64),
            };
            offset = (offset + align - 1) / align * align;
            slots.push(Slot { id, outer, by_ref, offset });
            offset += size;
        }
        (slots, (offset + 7) / 8 * 8)
    }

    #[allow(clippy::too_many_arguments)]
    fn outline_closure(
        &mut self,
        params: &[ClosureParam],
        param_tys: &[Type],
        ret: &Type,
        body: &Expr,
        slots: &[Slot],
        dims_offset: i64,
        dims: &[(String, Operand)],
    ) -> Body {
        let mut thunk = self.outlined_lowerer(ret.clone());
        thunk.span = expr_span(body);
        let env = thunk.declare_local(Some("__env".to_string()), I64, false);
        let mut param_locals = Vec::with_capacity(params.len());
        for (param, ty) in params.iter().zip(param_tys) {
            let name = if let Pat::Ident(name, _) = &param.pattern { Some(name.clone()) } else { None };
            param_locals.push((&param.pattern, thunk.declare_local(name, ty.clone(), false), ty));
        }
        thunk.load_dimension_captures(env, dims_offset, dims);
        for slot in slots {
            let Captured { ty, name, .. } = slot.outer.clone();
            if matches!(ty, Type::Unit | Type::Never) {
                let unit = thunk.declare_local(name, ty, false);
                thunk.bind(slot.id, unit);
                continue;
            }
            let mut address = thunk.offset_address(env, slot.offset);
            if slot.by_ref {
                let outer = thunk.declare_local(None, I64, false);
                thunk.push(Statement::Assign(Place::Local(outer), Rvalue::Load { address: copy(address), ty: I64 }));
                address = outer;
            }
            let place = at(address, ty.clone());
            thunk.captured.insert(slot.id, Captured { place, ty, name });
        }
        for (pattern, local, ty) in param_locals {
            match pattern {
                Pat::Ident(..) => thunk.bind(self.binding_id(pattern), local),
                // A destructuring parameter arrives whole in its argument slot and is taken apart there.
                _ => thunk.bind_pattern_at(pattern, Place::Local(local), ty.clone(), false, None),
            }
        }
        let result = thunk.lower_operand(body);
        thunk.finish_current(Terminator::Return(result));

        self.outlined.append(&mut thunk.outlined);
        thunk.into_body(self.profile, 1 + params.len(), ret.clone(), expr_span(body)).0
    }

    /// The value the name of a `fn` item has: a static environment whose thunk
    /// calls the item.
    pub(super) fn lower_fn_item_value(&mut self, name: &str, ty: Type) -> Operand {
        let Type::Fn(param_tys, ret, ..) = &ty else { panic!("`{name}` is not a function, but `{}`", ty.name()) };
        let mut thunk = self.outlined_lowerer(ret.as_ref().clone());
        thunk.span = self.span;
        thunk.declare_local(Some("__env".to_string()), I64, false);
        let args: Vec<(Operand, Type)> = param_tys
            .iter()
            .map(|ty| {
                let param = Place::Local(thunk.declare_local(None, ty.clone(), false));
                (if thunk.is_copy(ty) { Operand::Copy(param) } else { Operand::Move(param) }, ty.clone())
            })
            .collect();
        let callee = self.registry.function(name);
        let (key, slots) = thunk.instance_of(&[], callee, &[]);
        let target = CallTarget(self.instantiations.record(&self.registry.symbol(name), &key));
        let mut call_args = thunk.hidden_values(&[], callee, &slots, &[], &args);
        call_args.extend(args.into_iter().map(|(operand, _)| operand));
        let result = thunk.emit_call(target, call_args, ret.as_ref().clone());
        thunk.finish_current(Terminator::Return(result));
        self.outlined.append(&mut thunk.outlined);
        let body = thunk.into_body(self.profile, 1 + param_tys.len(), ret.as_ref().clone(), self.span).0;
        let thunk_name = fresh_thunk_name("item");
        self.outlined.push((thunk_name.clone(), body));

        let value = self.declare_local(None, ty.clone(), false);
        self.push(Statement::Assign(Place::Local(value), Rvalue::StaticEnv(thunk_name)));
        Operand::Move(Place::Local(value))
    }

    pub(super) fn lower_closure_call(&mut self, closure: Place, args: &[Expr], expr: &Expr) -> Operand {
        let args = self.lower_operand_values(args);
        let ty = self.type_of(expr);
        self.call_closure(closure, args, ty)
    }

    pub(super) fn call_closure(&mut self, closure: Place, args: Vec<Operand>, ty: Type) -> Operand {
        let callee = self.declare_local(None, I64, false);
        self.push(Statement::Assign(
            Place::Local(callee),
            Rvalue::Load { address: Operand::Copy(closure.clone()), ty: I64 },
        ));
        let mut lowered = vec![Operand::Copy(closure)];
        lowered.extend(args);
        let destination = if matches!(ty, Type::Unit | Type::Never) {
            None
        } else {
            Some(Place::Local(self.declare_local(None, ty.clone(), false)))
        };
        let resume = self.reserve_block();
        self.finish_current(Terminator::CallIndirect {
            callee: copy(callee),
            args: lowered,
            destination: destination.clone(),
            resume,
            c_signature: None,
        });
        self.switch_to(resume);
        if ty == Type::Never {
            self.terminate_and_abandon(Terminator::Unreachable);
        }
        match destination {
            Some(place) if self.is_copy(&ty) => Operand::Copy(place),
            Some(place) => Operand::Move(place),
            None => Operand::Constant(Constant::Unit),
        }
    }

    /// The function value behind any number of borrows of it.
    pub(super) fn function_place(&self, mut place: Place, mut ty: Type) -> (Place, Type) {
        while let Type::Borrow { ty: inner, .. } = ty {
            place = Place::Deref { address: Box::new(Operand::Copy(place)), ty: inner.as_ref().clone() };
            ty = *inner;
        }
        (place, ty)
    }
}

/// The function that drops the captures an environment owns.
fn outline_env_drop(owned: &[&Slot], profile: Profile, span: Span) -> Body {
    let env = Local(0);
    let mut locals = vec![LocalDecl { name: Some("__env".to_string()), ty: I64, mutable: false }];
    let mut statements = Vec::new();
    for slot in owned {
        let address = Local(locals.len() as u32);
        locals.push(LocalDecl { name: None, ty: I64, mutable: false });
        statements
            .push(Statement::Assign(Place::Local(address), Rvalue::BinaryOp(BinOp::Add, copy(env), int(slot.offset))));
        statements.push(Statement::Drop(at(address, slot.outer.ty.clone())));
    }
    Body {
        locals,
        blocks: vec![BasicBlock { statements, terminator: Terminator::Return(Operand::Constant(Constant::Unit)) }],
        profile,
        param_count: 1,
        extern_c: false,
        generator_params: None,
        signature: None,
        return_ty: Type::Unit,
        span,
        spans: Vec::new(),
    }
}
