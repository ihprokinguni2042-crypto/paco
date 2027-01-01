//! Lowering of the `Eq`, `Ord`, `Hash` and `Display` the compiler supplies itself: on
//! primitives, and with `Clone` on tuples, element by element.

use super::*;

/// Element `index` of the tuple at `base`.
pub(super) fn tuple_field(base: &Place, index: usize) -> Place {
    Place::Field { base: Box::new(base.clone()), field: index.to_string() }
}

impl Lowerer<'_> {
    /// `left == right`, or `left != right` when `ne`, for operands that are
    /// not a struct or an enum. Both are only read.
    pub(super) fn lower_native_eq(&mut self, ne: bool, left: &Expr, right: &Expr) -> Operand {
        let (left, ty) = self.lower_read_place(left, has_effects(right));
        let (right, _) = self.lower_read_place(right, false);
        let result = self.declare_local(None, Type::Bool, false);
        let differ = self.reserve_block();
        let done = self.reserve_block();
        self.branch_unless_equal(left, right, &ty, differ);
        for (block, equal) in [(None, true), (Some(differ), false)] {
            if let Some(block) = block {
                self.switch_to(block);
            }
            let value = Operand::Constant(Constant::Bool(equal != ne));
            self.push(Statement::Assign(Place::Local(result), Rvalue::Use(value)));
            self.finish_current(Terminator::Goto(done));
        }
        self.switch_to(done);
        Operand::Copy(Place::Local(result))
    }

    /// `hash`, `eq`, `cmp`, `display` and a tuple's `clone` on a type whose traits the compiler supplies,
    /// unless a `methods` block declares the method; `None` for any other call.
    pub(super) fn lower_native_trait_method(
        &mut self,
        receiver: &Expr,
        receiver_ty: &Type,
        method: &str,
        args: &[Expr],
    ) -> Option<Operand> {
        let ty = strip_all_borrows(receiver_ty);
        if method == "clone"
            && args.is_empty()
            && matches!(ty, Type::Array(_))
            && paco_types::is_copy(ty, &std::collections::HashSet::new())
        {
            let (place, _) = self.lower_read_place(receiver, false);
            let copy = self.declare_local(None, ty.clone(), false);
            self.push(Statement::Assign(Place::Local(copy), Rvalue::Use(Operand::Copy(place))));
            return Some(Operand::Move(Place::Local(copy)));
        }
        let native =
            matches!(ty, Type::Int(_) | Type::Float(_) | Type::Bool | Type::Char | Type::String | Type::Tuple(_));
        if !native || self.registry.find_method_decl(&ty.name(), method).is_some() {
            return None;
        }
        match (method, args) {
            ("hash", [seed]) => Some(self.lower_native_hash(receiver, seed)),
            ("eq", [other]) => Some(self.lower_native_eq(false, receiver, other)),
            ("clone", []) if matches!(ty, Type::Tuple(_)) => {
                let (place, ty) = self.lower_read_place(receiver, false);
                Some(self.clone_place(place, &ty))
            }
            ("display", []) if !matches!(ty, Type::String) => Some(self.lower_native_display(receiver)),
            ("cmp", [other]) => Some(self.lower_native_cmp(receiver, other)),
            _ => None,
        }
    }

    /// `expr.display()` on a primitive or a tuple, `(1, a)`.
    pub(super) fn lower_native_display(&mut self, expr: &Expr) -> Operand {
        let (place, ty) = self.lower_read_place(expr, false);
        self.display_place(place, &ty)
    }

    fn display_place(&mut self, place: Place, ty: &Type) -> Operand {
        let (place, ty, _) = follow_borrows(place, ty.clone(), None);
        match &ty {
            Type::Tuple(items) => {
                let text = |text: &str| Operand::Constant(Constant::Str(text.to_string()));
                let mut parts = vec![text("(")];
                for (index, item) in items.iter().enumerate() {
                    if index > 0 {
                        parts.push(text(", "));
                    }
                    parts.push(self.display_place(tuple_field(&place, index), item));
                }
                parts.push(text(")"));
                self.concat_strings(parts)
            }
            Type::Struct(..) | Type::Enum(..) | Type::Array(..) | Type::String => {
                let value = self.borrow_of(place, &ty);
                self.call_operator_method(&ty, "display", vec![value], Type::String)
            }
            _ => self.primitive_to_string(Operand::Copy(place), &ty),
        }
    }

    /// `left.cmp(right)` on a primitive or a tuple. Both are only read.
    pub(super) fn lower_native_cmp(&mut self, left: &Expr, right: &Expr) -> Operand {
        let (left, ty) = self.lower_read_place(left, has_effects(right));
        let (right, _) = self.lower_read_place(right, false);
        self.compare_places(left, right, &ty)
    }

    /// The order of the values at `left` and `right`: a negative number, 0 or
    /// a positive one. A tuple's is that of its first elements to differ.
    fn compare_places(&mut self, left: Place, right: Place, ty: &Type) -> Operand {
        let (left, _, _) = follow_borrows(left, ty.clone(), None);
        let (right, ty, _) = follow_borrows(right, ty.clone(), None);
        let i64_ty = Type::Int(IntWidth::I64);
        match &ty {
            Type::Tuple(items) => {
                let zero = || Operand::Constant(Constant::Int(0, IntWidth::I64));
                let order = self.declare_local(None, i64_ty, false);
                self.push(Statement::Assign(Place::Local(order), Rvalue::Use(zero())));
                let done = self.reserve_block();
                for (index, item) in items.iter().enumerate() {
                    let element = self.compare_places(tuple_field(&left, index), tuple_field(&right, index), item);
                    self.push(Statement::Assign(Place::Local(order), Rvalue::Use(element)));
                    let same = self.binary(BinOp::Eq, Operand::Copy(Place::Local(order)), zero(), Type::Bool);
                    self.branch_unless(same, done);
                }
                self.finish_current(Terminator::Goto(done));
                self.switch_to(done);
                Operand::Copy(Place::Local(order))
            }
            Type::Struct(..) | Type::Enum(..) | Type::Array(..) => {
                let operands = vec![self.borrow_of(left, &ty), self.borrow_of(right, &ty)];
                self.call_operator_method(&ty, "cmp", operands, i64_ty)
            }
            _ => self.compare_primitives(left, right, ty),
        }
    }

    /// -1, 0 or 1. Floats follow the order of `sort`, with every NaN last.
    fn compare_primitives(&mut self, left: Place, right: Place, ty: Type) -> Operand {
        let (left, right) = match ty {
            Type::Float(width) => (self.total_order_key(left, width), self.total_order_key(right, width)),
            _ => (Operand::Copy(left), Operand::Copy(right)),
        };
        let i64_ty = Type::Int(IntWidth::I64);
        let [greater, less] = [BinOp::Gt, BinOp::Lt].map(|op| {
            let holds = self.binary(op, left.clone(), right.clone(), Type::Bool);
            let number = self.declare_local(None, i64_ty.clone(), false);
            let cast = Rvalue::Cast { operand: holds, target: i64_ty.clone() };
            self.push(Statement::Assign(Place::Local(number), cast));
            Operand::Copy(Place::Local(number))
        });
        self.binary(BinOp::WrappingSub, greater, less, i64_ty)
    }

    /// The float's bits as a signed integer that orders as the float does: a
    /// negative one has every bit but its sign inverted, and every NaN is the
    /// greatest integer.
    fn total_order_key(&mut self, place: Place, width: FloatWidth) -> Operand {
        let (bits, sign_shift, magnitude, infinity) = match width {
            FloatWidth::F64 => (IntWidth::I64, 63, i64::MAX, 0x7ff0 << 48),
            FloatWidth::F32 => (IntWidth::I32, 31, i64::from(i32::MAX), 0x7f80_0000),
            FloatWidth::F16 => (IntWidth::I16, 15, i64::from(i16::MAX), 0x7c00),
            FloatWidth::BF16 => (IntWidth::I16, 15, i64::from(i16::MAX), 0x7f80),
            FloatWidth::F8E4M3 | FloatWidth::F8E5M2 => unreachable!("FP8 does not satisfy `Ord`"),
        };
        let ty = Type::Int(bits);
        let (address, _) = self.borrow_of(place, &Type::Float(width));
        let value = Operand::Copy(Place::Deref { address: Box::new(address), ty: ty.clone() });
        let constant = |value| Operand::Constant(Constant::Int(value, bits));
        let sign = self.binary(BinOp::Shr, value.clone(), constant(sign_shift), ty.clone());
        let inverted = self.binary(BinOp::BitAnd, sign, constant(magnitude), ty.clone());
        let key = self.binary(BinOp::BitXor, value.clone(), inverted, ty.clone());
        // Every bit set for a NaN and none for another value.
        let unsigned = self.binary(BinOp::BitAnd, value, constant(magnitude), ty.clone());
        let is_nan = self.binary(BinOp::Gt, unsigned, constant(infinity), Type::Bool);
        let number = self.declare_local(None, ty.clone(), false);
        self.push(Statement::Assign(Place::Local(number), Rvalue::Cast { operand: is_nan, target: ty.clone() }));
        let nan = self.binary(BinOp::WrappingSub, constant(0), Operand::Copy(Place::Local(number)), ty.clone());
        let key = self.binary(BinOp::BitOr, key, nan.clone(), ty.clone());
        let sign = self.binary(BinOp::BitAnd, nan, constant(!magnitude), ty.clone());
        self.binary(BinOp::BitXor, key, sign, ty)
    }

    /// Where to read the value of `expr`, and its type: the referent of a
    /// borrow. A value that copies is fixed here when `later_effects`, code
    /// that runs before the read, could change it; the borrow checker keeps
    /// any other from changing.
    pub(super) fn lower_read_place(&mut self, expr: &Expr, later_effects: bool) -> (Place, Type) {
        let ty = self.symbolic_type_of(expr);
        let erased = paco_types::erase_symbolic(&ty);
        let place = if matches!(erased, Type::Borrow { .. }) || later_effects && self.is_copy(&erased) {
            let value = self.lower_operand(expr);
            let held = self.declare_local(None, erased, false);
            self.push(Statement::Assign(Place::Local(held), Rvalue::Use(value)));
            Place::Local(held)
        } else {
            if later_effects {
                self.evaluate_place_operands(expr, true);
            }
            self.lower_place(expr)
        };
        let (place, ty, _) = follow_borrows(place, ty, None);
        (place, ty)
    }

    /// Continues in the current block only if the values at `left` and
    /// `right` are equal; otherwise jumps to `differ`.
    fn branch_unless_equal(&mut self, left: Place, right: Place, ty: &Type, differ: BasicBlockId) {
        let (left, _, _) = follow_borrows(left, ty.clone(), None);
        let (right, ty, _) = follow_borrows(right, ty.clone(), None);
        let equal = match &ty {
            Type::Tuple(items) => {
                for (index, item) in items.iter().enumerate() {
                    self.branch_unless_equal(tuple_field(&left, index), tuple_field(&right, index), item, differ);
                }
                return;
            }
            Type::Struct(..) | Type::Enum(..) | Type::Array(..) => {
                let operands = vec![self.borrow_of(left, &ty), self.borrow_of(right, &ty)];
                self.call_operator_method(&ty, "eq", operands, Type::Bool)
            }
            _ => self.binary(BinOp::Eq, Operand::Copy(left), Operand::Copy(right), Type::Bool),
        };
        self.branch_unless(equal, differ);
    }

    /// A clone of the value at `place`, whose type satisfies `Clone`. A
    /// tuple's elements are cloned in order.
    pub(super) fn clone_place(&mut self, place: Place, ty: &Type) -> Operand {
        let erased = paco_types::erase_symbolic(ty);
        match ty {
            Type::Tuple(items) => {
                let mut fields = Vec::with_capacity(items.len());
                for (index, item) in items.iter().enumerate() {
                    fields.push(self.clone_place(tuple_field(&place, index), item));
                }
                let tuple = self.declare_local(None, erased.clone(), false);
                let value = Rvalue::Aggregate { ty: erased.clone(), variant: None, fields };
                self.push(Statement::Assign(Place::Local(tuple), value));
                if self.is_copy(&erased) {
                    Operand::Copy(Place::Local(tuple))
                } else {
                    Operand::Move(Place::Local(tuple))
                }
            }
            Type::Fn(..) => {
                let clone = self.declare_local(None, erased, false);
                self.push(Statement::Assign(Place::Local(clone), Rvalue::Clone(place)));
                Operand::Move(Place::Local(clone))
            }
            Type::Struct(name, _) if self.is_sender(name) => {
                let clone = self.declare_local(None, erased, false);
                self.push(Statement::Assign(Place::Local(clone), Rvalue::Clone(place)));
                Operand::Move(Place::Local(clone))
            }
            Type::Struct(name, _) if self.is_counted(name) => {
                self.emit_call(CallTarget("$cell::clone".to_string()), vec![Operand::Copy(place)], erased)
            }
            Type::Struct(..) | Type::Enum(..) | Type::Array(..) | Type::String => {
                let value = self.borrow_of(place, ty);
                self.call_operator_method(ty, "clone", vec![value], erased)
            }
            _ => Operand::Copy(place),
        }
    }

    pub(super) fn borrow_of(&mut self, place: Place, ty: &Type) -> (Operand, Type) {
        let ty = Type::Borrow { mutable: false, ty: Box::new(paco_types::erase_symbolic(ty)) };
        let borrow = self.declare_local(None, ty.clone(), false);
        self.push(Statement::Assign(Place::Local(borrow), Rvalue::Ref { mutable: false, place }));
        (Operand::Copy(Place::Local(borrow)), ty)
    }

    /// Calls `method` of a trait the compiler knows on `ty`, a struct, an enum,
    /// an array or a `string`; `operands` are the receiver and the arguments.
    pub(super) fn call_operator_method(
        &mut self,
        ty: &Type,
        method: &str,
        operands: Vec<(Operand, Type)>,
        result: Type,
    ) -> Operand {
        let type_name = type_name_of(ty).unwrap_or_else(|| ty.name());
        let callee = self.callee(ty, &type_name, method, None);
        let (target, slots) = self.instance(&callee, &callee.args);
        let mut call_args = self.hidden_values(callee.owner, callee.function, &slots, &callee.args, &operands);
        call_args.extend(operands.into_iter().map(|(operand, _)| operand));
        self.emit_call(target, call_args, result)
    }
}

pub(super) fn strip_all_borrows(mut ty: &Type) -> &Type {
    while let Type::Borrow { ty: referent, .. } = ty {
        ty = referent;
    }
    ty
}
