//! Which function a method call reaches: a method of the qualified block for
//! the trait the call goes through (spec §6), or an inherent one.

use paco_types::TraitCall;

use super::*;
use crate::dims::Slot;
use crate::impls::Names;

/// The function a call reaches, and the type arguments (dimension names
/// kept) of its owner: the type, or the qualified block.
pub(crate) struct Callee<'a> {
    pub(crate) symbol: String,
    pub(crate) function: Option<&'a FnDecl>,
    pub(crate) owner: &'a [GenericParam],
    pub(crate) args: Vec<Type>,
}

/// The trait whose method the compiler itself calls by this name.
fn operator_trait(method: &str) -> Option<&'static str> {
    Some(match method {
        "add" => "Add",
        "sub" => "Sub",
        "mul" => "Mul",
        "div" => "Div",
        "rem" => "Rem",
        "neg" => "Neg",
        "eq" => "Eq",
        "cmp" => "Ord",
        "hash" => "Hash",
        "display" => "Display",
        "clone" => "Clone",
        "extent" => "Shaped",
        "next" => "Iter",
        _ => return None,
    })
}

impl<'a> Lowerer<'a> {
    fn with_impls<T>(&self, read: impl FnOnce(&ImplTable<'a>, Names<'_>) -> T) -> T {
        let names = Names { prefix: &self.registry.own_qualifier, own_types: self.typed.own_types() };
        match self.registry.impls() {
            Some(impls) => read(impls, names),
            None => read(&ImplTable::new(&[(self.typed, names.prefix)]), names),
        }
    }

    /// `method` of the qualified block for `trait_id<args>` on `ty`, a value's
    /// type or a borrow of it.
    pub(super) fn trait_callee(&self, ty: &Type, trait_id: &str, args: &[Type], method: &str) -> Option<Callee<'a>> {
        let ty = strip_borrow(ty);
        self.with_impls(|impls, names| impls.method(names, ty, trait_id, args, method))
    }

    /// The body a trait gives the method `call` names, when the type the call
    /// is on inherits it.
    pub(super) fn inherited_callee(&self, call: &TraitCall) -> Option<Callee<'a>> {
        let ty = self.symbolic(call.inherits.as_ref()?);
        let args: Vec<Type> = call.args.iter().map(|arg| self.symbolic(arg)).collect();
        self.with_impls(|impls, names| impls.inherited(names, &ty, &call.trait_id, &args, &call.method))
    }

    /// What `call`, on a value of type `ty` or a borrow of it, reaches when it
    /// is a method of a trait's: one of the type's block, or the trait's own.
    pub(super) fn traced_callee(&self, ty: &Type, call: &TraitCall) -> Option<Callee<'a>> {
        self.inherited_callee(call).or_else(|| {
            let args: Vec<Type> = call.args.iter().map(|arg| self.symbolic(arg)).collect();
            self.trait_callee(ty, &call.trait_id, &args, &call.method)
        })
    }

    /// The `method` that `symbol` names, when it has no trait and its block
    /// keys it by its own parameters.
    pub(super) fn inner_dimension_callee(&self, ty: &Type, method: &str, symbol: &str) -> Option<Callee<'a>> {
        self.with_impls(|impls, names| impls.inner_dimension(names, strip_borrow(ty), method, symbol))
    }

    pub(super) fn inherent_callee(&self, ty: &Type, type_name: &str, method: &str) -> Callee<'a> {
        let symbol = self.registry.symbol(&format!("{type_name}::{method}"));
        if let Some(callee) = self.inner_dimension_callee(ty, method, &symbol) {
            return callee;
        }
        Callee {
            symbol,
            function: self.registry.find_method_decl(type_name, method).map(|(function, _)| function),
            owner: self.registry.owner_generics(type_name),
            args: nominal_type_args(ty).to_vec(),
        }
    }

    /// What `method` on `ty` reaches. Without a `call` the compiler wrote the
    /// call itself, for one of the traits it knows.
    pub(super) fn callee(&self, ty: &Type, type_name: &str, method: &str, call: Option<&TraitCall>) -> Callee<'a> {
        if let Some(callee) = call.and_then(|call| self.traced_callee(ty, call)) {
            return callee;
        }
        let inherent = self.inherent_callee(ty, type_name, method);
        if inherent.function.is_none()
            && let Some(callee) = operator_trait(method).and_then(|id| self.trait_callee(ty, id, &[], method))
        {
            return callee;
        }
        inherent
    }

    pub(super) fn has_block_method(&self, ty: &Type, method: &str) -> bool {
        self.with_impls(|impls, names| impls.defines(names, strip_borrow(ty), method))
    }

    /// The instance of `callee` with `args`, its owner's and its own type
    /// arguments, and the hidden dimension arguments it takes.
    pub(super) fn instance(&self, callee: &Callee<'a>, args: &[Type]) -> (CallTarget, Vec<Slot>) {
        let (key, slots) = self.instance_of(callee.owner, callee.function, args);
        (CallTarget(self.instantiations.record(&callee.symbol, &key)), slots)
    }

    /// `receiver.method(args)`, once `callee` is known.
    pub(super) fn lower_callee(
        &mut self,
        callee: Callee<'a>,
        receiver: &Expr,
        args: &[Expr],
        call_expr: &Expr,
        borrow_args: bool,
        result_ty: Option<Type>,
    ) -> Operand {
        let mut symbolic = callee.args.clone();
        symbolic.extend(self.own_generic_args(call_expr));
        let (target, slots) = self.instance(&callee, &symbolic);

        let receiver_ty = self.single_borrow(receiver);
        // `other: &Self` of `T: Eq` and `T: Ord`, with `T` a reference.
        if let Some(call) = self.typed.trait_call(call_expr)
            && matches!(call.trait_id.as_str(), "Eq" | "Ord")
        {
            for arg in args {
                let nested = matches!(self.type_of(arg), Type::Borrow { ty, .. } if matches!(*ty, Type::Borrow { .. }));
                if nested && has_effects(receiver) && !self.evaluated.contains_key(receiver) {
                    self.evaluate_now(receiver);
                }
                self.single_borrow(arg);
            }
        }
        let lowered = self.lower_receiver_and_arguments(receiver, receiver_ty, callee.function, args, borrow_args);
        let mut call_args = self.hidden_values(callee.owner, callee.function, &slots, &symbolic, &lowered);
        call_args.extend(lowered.into_iter().map(|(operand, _)| operand));

        let ty = result_ty.unwrap_or_else(|| self.type_of(call_expr));
        self.emit_call(target, call_args, ty)
    }

    /// `T::function(args)` of a trait: `T` is a type, or a parameter the
    /// instance binds to one.
    pub(super) fn lower_trait_function(
        &mut self,
        ty: &Ty,
        call: &TraitCall,
        args: &[Expr],
        call_expr: &Expr,
    ) -> Operand {
        let bound = match ty {
            Ty::Path(path, _) if path.len() == 1 => self.substitutions.get(&path[0]).cloned(),
            _ => None,
        };
        let owner = bound
            .or_else(|| self.typed.call_target(call_expr).map(|target| self.symbolic(target)))
            .unwrap_or_else(|| self.symbolic_type_of(call_expr));
        let type_name = type_name_of(&owner).unwrap_or_else(|| owner.name());
        let callee = self.callee(&owner, &type_name, &call.method, Some(call));
        let mut symbolic = callee.args.clone();
        symbolic.extend(self.own_generic_args(call_expr));
        let (target, slots) = self.instance(&callee, &symbolic);
        let lowered = self.lower_operands(args);
        let mut call_args = self.hidden_values(callee.owner, callee.function, &slots, &symbolic, &lowered);
        call_args.extend(lowered.into_iter().map(|(operand, _)| operand));
        let ty = self.type_of(call_expr);
        self.emit_call(target, call_args, ty)
    }

    /// The last borrow of a chain of them: `&T` from a `&&T`.
    pub(super) fn innermost_borrow(&mut self, mut operand: Operand, ty: &Type) -> Operand {
        let mut ty = ty;
        while let Type::Borrow { ty: referent, .. } = ty
            && matches!(referent.as_ref(), Type::Borrow { .. })
        {
            operand = Operand::Copy(Place::Deref { address: Box::new(operand), ty: referent.as_ref().clone() });
            ty = referent;
        }
        operand
    }

    /// Reads a value behind several borrows, as a parameter bound to a
    /// reference makes it, down to the last one, and gives its type then.
    pub(super) fn single_borrow(&mut self, expr: &Expr) -> Type {
        let ty = self.type_of(expr);
        let mut single = &ty;
        while let Type::Borrow { ty: referent, .. } = single
            && matches!(referent.as_ref(), Type::Borrow { .. })
        {
            single = referent;
        }
        if *single != ty {
            let operand = self.lower_operand(expr);
            let operand = self.innermost_borrow(operand, &ty);
            let temp = self.declare_local(None, single.clone(), false);
            self.push(Statement::Assign(Place::Local(temp), Rvalue::Use(operand)));
            self.evaluated.insert(expr, temp);
        }
        single.clone()
    }

    /// `value.clone()` through `T: Clone` with `T` a `&U`: the reference
    /// itself, whatever `U` is.
    pub(super) fn lower_reference_clone(&mut self, receiver: &Expr, call: &TraitCall) -> Option<Operand> {
        if call.trait_id != "Clone" || call.target.is_some() {
            return None;
        }
        let written = self.typed.type_of(receiver)?;
        let (parameter, borrowed) = match written {
            Type::Borrow { ty, .. } => (ty.as_ref(), true),
            ty => (ty, false),
        };
        let ty = paco_types::erase_symbolic(&self.symbolic(parameter));
        if !matches!(ty, Type::Borrow { .. }) {
            return None;
        }
        let value = self.lower_operand(receiver);
        Some(match borrowed {
            true => Operand::Copy(Place::Deref { address: Box::new(value), ty }),
            false => value,
        })
    }
}
