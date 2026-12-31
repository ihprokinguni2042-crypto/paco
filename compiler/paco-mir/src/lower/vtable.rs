//! Trait objects (spec §6). A `&dyn Trait` is a `paco_types::dyn_pair` of the
//! value's address and its type's vtable; a `Box<dyn Trait>`, `Rc<dyn Trait>`
//! or `Arc<dyn Trait>` owns the same two words, the first being the pointer
//! that owns the value. A vtable is a constant table: the value's drop glue,
//! size and alignment, then the address of each of the trait's methods in
//! declaration order.

use paco_types::{Coercion, CoercionKind};

use super::*;
use crate::glue::{CELL_COUNT_OFFSET, CELL_VALUE_OFFSET, VTABLE_HEADER, dyn_owner};

fn address_ty() -> Type {
    Type::RawPointer { mutable: false, ty: Box::new(Type::Unit) }
}

fn word(base: &Place, index: usize) -> Operand {
    Operand::Copy(Place::Field { base: Box::new(base.clone()), field: index.to_string() })
}

/// Whether `function` receives its `&self` as a value: a number, `bool` or
/// `char` is.
fn takes_self_by_value(concrete: &Type, function: &FnDecl) -> bool {
    matches!(concrete, Type::Int(_) | Type::Float(_) | Type::Bool | Type::Char)
        && matches!(function.params.first().map(|param| &param.ty), Some(Ty::Borrow { mutable: false, .. }))
}

impl Lowerer<'_> {
    /// `expr` as the trait object, or the view, `coercion` makes of it.
    pub(super) fn lower_dyn_coercion(&mut self, expr: &Expr, coercion: &Coercion) -> Operand {
        let outer = std::mem::replace(&mut self.uncoerced, expr.node());
        let operand = self.lower_uncoerced(expr, coercion);
        self.uncoerced = outer;
        operand
    }

    fn lower_uncoerced(&mut self, expr: &Expr, coercion: &Coercion) -> Operand {
        if coercion.kind == CoercionKind::View {
            let place = self.lower_place_through_borrows(expr);
            return Operand::Copy(self.lower_object_pair(place, paco_types::BOX));
        }
        if coercion.kind == CoercionKind::Array {
            return self.lower_array_view(expr, &coercion.target);
        }
        let data = self.lower_operand(expr);
        let symbolic = match (coercion.kind, self.symbolic_type_of(expr)) {
            (CoercionKind::Owned, Type::Struct(_, args)) => args[0].clone(),
            (_, ty) => strip_borrow(&ty).clone(),
        };
        let concrete = paco_types::erase_symbolic(&symbolic);
        let type_name = type_name_of(&concrete).unwrap_or_else(|| concrete.name());
        let typed = self.typed;
        let trait_name = coercion.trait_name.as_str();
        let trait_id = typed.dyn_trait(trait_name).unwrap_or(trait_name);
        let mut methods = Vec::new();
        for method in typed.dyn_methods(trait_name) {
            let call = paco_types::TraitCall {
                trait_id: trait_id.to_string(),
                args: Vec::new(),
                method: method.clone(),
                target: None,
                receiver_is_argument: false,
                inherits: Some(symbolic.clone()),
            };
            let callee = self
                .traced_callee(&symbolic, &call)
                .unwrap_or_else(|| self.inherent_callee(&symbolic, &type_name, method));
            let (target, slots) = self.instance(&callee, &callee.args);
            // The type checker rejects these (`PACO-E0364`): a vtable call passes none.
            assert!(slots.is_empty(), "`{type_name}::{method}` takes hidden dimension arguments");
            methods.push(match callee.function {
                Some(function) if takes_self_by_value(&concrete, function) => {
                    self.outline_by_address(target, function, &concrete)
                }
                _ => target.0,
            });
        }
        let vtable = self.declare_local(None, address_ty(), false);
        self.push(Statement::Assign(Place::Local(vtable), Rvalue::Vtable { ty: concrete, methods }));
        let object_ty = paco_types::erase_symbolic(&coercion.target);
        let object = self.declare_local(None, object_ty.clone(), false);
        self.push(Statement::Assign(
            Place::Local(object),
            Rvalue::Aggregate {
                ty: object_ty.clone(),
                variant: None,
                fields: vec![data, Operand::Copy(Place::Local(vtable))],
            },
        ));
        self.binding_operand(Place::Local(object), &object_ty)
    }

    /// A function that calls `target`, whose `&self` is passed as the value
    /// itself, with the value at the address a vtable call passes.
    fn outline_by_address(&mut self, target: CallTarget, function: &FnDecl, concrete: &Type) -> String {
        let written = |ty: &Ty| self.layouts.written_ty(ty);
        let params: Vec<Type> = function.params[1..].iter().map(|param| written(&param.ty)).collect();
        let ret = function.return_ty.as_ref().map_or(Type::Unit, written);
        let mut thunk = self.outlined_lowerer(ret.clone());
        thunk.span = self.span;
        let self_ty = Type::Borrow { mutable: false, ty: Box::new(concrete.clone()) };
        let address = thunk.declare_local(None, self_ty, false);
        let address = Box::new(Operand::Copy(Place::Local(address)));
        let mut args = vec![Operand::Copy(Place::Deref { address, ty: concrete.clone() })];
        for ty in &params {
            let param = Place::Local(thunk.declare_local(None, ty.clone(), false));
            args.push(thunk.binding_operand(param, ty));
        }
        let result = thunk.emit_call(target, args, ret.clone());
        thunk.finish_current(Terminator::Return(result));
        let body = thunk.into_body(self.profile, 1 + params.len(), ret, self.span).0;
        let name = fresh_thunk_name("dyn");
        self.outlined.push((name.clone(), body));
        name
    }

    /// The `&dyn Trait` of the value that the object at `place` owns.
    fn lower_object_pair(&mut self, place: Place, owner: &str) -> Place {
        let data = if owner == paco_types::BOX {
            word(&place, 0)
        } else {
            let block = self.declare_local(None, Type::Int(IntWidth::I64), false);
            self.push(Statement::Assign(
                Place::Local(block),
                Rvalue::Cast { operand: word(&place, 0), target: Type::Int(IntWidth::I64) },
            ));
            let value = self.offset_address(block, i64::from(CELL_VALUE_OFFSET));
            let address = self.declare_local(None, address_ty(), false);
            self.push(Statement::Assign(
                Place::Local(address),
                Rvalue::Cast { operand: Operand::Copy(Place::Local(value)), target: address_ty() },
            ));
            Operand::Copy(Place::Local(address))
        };
        let ty = paco_types::dyn_pair();
        let pair = self.declare_local(None, ty.clone(), false);
        self.push(Statement::Assign(
            Place::Local(pair),
            Rvalue::Aggregate { ty, variant: None, fields: vec![data, word(&place, 1)] },
        ));
        Place::Local(pair)
    }

    /// `clone` or `strong_count` of an `Rc<dyn Trait>` or `Arc<dyn Trait>`.
    pub(super) fn lower_dyn_owner_method(&mut self, op: &str, receiver: &Expr, held: Type) -> Operand {
        let place = self.lower_place_through_borrows(receiver);
        if op == "clone" {
            let copy = self.declare_local(None, held, false);
            self.push(Statement::Assign(Place::Local(copy), Rvalue::Clone(place)));
            return Operand::Move(Place::Local(copy));
        }
        assert_eq!((op, CELL_COUNT_OFFSET), ("strong_count", 0));
        let count = Place::Deref { address: Box::new(word(&place, 0)), ty: Type::Int(IntWidth::I64) };
        let temp = self.declare_local(None, Type::Int(IntWidth::I64), false);
        self.push(Statement::Assign(Place::Local(temp), Rvalue::Use(Operand::Copy(count))));
        Operand::Copy(Place::Local(temp))
    }

    /// `receiver.method(args)` through the vtable of a `&dyn trait_name`
    /// receiver, or of one that owns its value, behind any number of further
    /// borrows.
    pub(super) fn lower_dyn_method_call(
        &mut self,
        receiver: &Expr,
        trait_name: &str,
        method: &str,
        args: &[Expr],
        call_expr: &Expr,
    ) -> Operand {
        let typed = self.typed;
        let methods = typed.dyn_methods(trait_name);
        let index = methods.iter().position(|name| name == method).expect("the type checker found the method");
        let table_ty = Type::Tuple(vec![address_ty(); VTABLE_HEADER + methods.len()]);
        let pair = self.lower_dyn_receiver(receiver, args.iter().any(has_effects));
        let vtable = word(&pair, 1);
        let callee = word(&Place::Deref { address: Box::new(vtable), ty: table_ty }, VTABLE_HEADER + index);
        let mut call_args = vec![word(&pair, 0)];
        call_args.extend(self.lower_operand_values(args));
        let ty = self.type_of(call_expr);
        let destination = if matches!(ty, Type::Unit) {
            None
        } else {
            Some(Place::Local(self.declare_local(None, ty.clone(), false)))
        };
        let resume = self.reserve_block();
        self.finish_current(Terminator::CallIndirect {
            callee,
            args: call_args,
            destination: destination.clone(),
            resume,
            c_signature: None,
        });
        self.switch_to(resume);
        match destination {
            Some(place) if self.is_copy(&ty) => Operand::Copy(place),
            Some(place) => Operand::Move(place),
            None => Operand::Constant(Constant::Unit),
        }
    }

    /// The place of the `dyn_pair` that `receiver` is or makes. `effects` says
    /// whether something that runs before the call may write to it.
    fn lower_dyn_receiver(&mut self, receiver: &Expr, effects: bool) -> Place {
        if let Some(owner) = dyn_owner(strip_borrow(&self.type_of(receiver))).map(str::to_string) {
            let place = self.lower_place_through_borrows(receiver);
            return self.lower_object_pair(place, &owner);
        }
        let mut operand = self.lower_operand(receiver);
        let mut ty = self.symbolic_type_of(receiver);
        while let Type::Borrow { ty: inner, .. } = ty
            && matches!(inner.as_ref(), Type::Borrow { .. })
        {
            let pointee = paco_types::erase_symbolic(&inner);
            operand = Operand::Copy(Place::Deref { address: Box::new(operand), ty: pointee });
            ty = *inner;
        }
        if effects {
            operand = self.freeze(operand, &paco_types::dyn_pair());
        }
        match operand {
            Operand::Copy(place) | Operand::Move(place) => place,
            constant @ Operand::Constant(_) => {
                let local = self.declare_local(None, paco_types::dyn_pair(), false);
                self.push(Statement::Assign(Place::Local(local), Rvalue::Use(constant)));
                Place::Local(local)
            }
        }
    }
}

/// The trait of a `&dyn Trait` value behind any number of borrows.
pub(super) fn dyn_trait_of(ty: &Type) -> Option<&str> {
    match ty {
        Type::Dyn(name) => Some(name),
        Type::Borrow { ty, .. } => dyn_trait_of(ty),
        _ => None,
    }
}
