//! Lowering of the per-type operations behind the collections: `hash`, a
//! 64-bit hash, and `slice_sort_native`, which sorts primitive slices in the
//! runtime.

use super::equality::tuple_field;
use super::*;

const U64: IntWidth = IntWidth::U64;

fn word(value: u64) -> Operand {
    Operand::Constant(Constant::Int(value as i64, U64))
}

impl Lowerer<'_> {
    /// `expr.hash(seed)` on a primitive or a tuple.
    pub(super) fn lower_native_hash(&mut self, expr: &Expr, seed: &Expr) -> Operand {
        let (place, ty) = self.lower_read_place(expr, has_effects(seed));
        let seed = self.lower_operand(seed);
        self.hash_place(place, &ty, &seed)
    }

    /// The hash of the value at `place`, read through its borrows. A tuple's
    /// folds its elements' hashes in order, so `(a, b)` and `(b, a)` differ.
    fn hash_place(&mut self, place: Place, ty: &Type, seed: &Operand) -> Operand {
        let (place, ty, _) = follow_borrows(place, ty.clone(), None);
        match &ty {
            Type::String => {
                let (text, _) = self.borrow_of(place, &ty);
                self.emit_call(CallTarget("string_hash".to_string()), vec![text, seed.clone()], Type::Int(U64))
            }
            Type::Struct(..) | Type::Enum(..) | Type::Array(..) => {
                let operands = vec![self.borrow_of(place, &ty), (seed.clone(), Type::Int(U64))];
                self.call_operator_method(&ty, "hash", operands, Type::Int(U64))
            }
            Type::Tuple(items) => {
                let mut hash = word(0);
                for (index, item) in items.iter().enumerate() {
                    let element = self.hash_place(tuple_field(&place, index), item, seed);
                    let folded = self.binary(BinOp::BitXor, hash, element, Type::Int(U64));
                    hash = self.mix(folded);
                }
                hash
            }
            _ => {
                let bits = self.declare_local(None, Type::Int(U64), false);
                self.push(Statement::Assign(
                    Place::Local(bits),
                    Rvalue::Cast { operand: Operand::Copy(place), target: Type::Int(U64) },
                ));
                let seeded =
                    self.binary(BinOp::BitXor, Operand::Copy(Place::Local(bits)), seed.clone(), Type::Int(U64));
                self.mix(seeded)
            }
        }
    }

    /// The 64-bit finalizer of MurmurHash3: every input bit affects every
    /// output bit, so masking the result to a table size stays uniform.
    fn mix(&mut self, value: Operand) -> Operand {
        let ty = Type::Int(U64);
        let mut h = value;
        for multiplier in [0xff51_afd7_ed55_8ccd_u64, 0xc4ce_b9fe_1a85_ec53] {
            let shifted = self.binary(BinOp::Shr, h.clone(), word(33), ty.clone());
            let folded = self.binary(BinOp::BitXor, h, shifted, ty.clone());
            h = self.binary(BinOp::WrappingMul, folded, word(multiplier), ty.clone());
        }
        let shifted = self.binary(BinOp::Shr, h.clone(), word(33), ty.clone());
        self.binary(BinOp::BitXor, h, shifted, ty)
    }

    /// Sorts in the runtime and yields `true` when the element type is a
    /// primitive the runtime sorts; yields `false` otherwise.
    pub(super) fn lower_slice_sort_native(&mut self, xs: &Expr, len: &Expr) -> Operand {
        let elem = match strip_borrow(&self.type_of(xs)) {
            Type::Slice(elem) => elem.as_ref().clone(),
            other => unreachable!("`slice_sort_native` takes a slice, found {other:?}"),
        };
        let kind = match elem {
            Type::Int(IntWidth::I8) => 0,
            Type::Int(IntWidth::I16) => 1,
            Type::Int(IntWidth::I32) => 2,
            Type::Int(IntWidth::I64) => 3,
            Type::Int(IntWidth::U8) | Type::Bool => 4,
            Type::Int(IntWidth::U16) => 5,
            Type::Int(IntWidth::U32) | Type::Char => 6,
            Type::Int(IntWidth::U64) => 7,
            Type::Float(FloatWidth::F32) => 8,
            Type::Float(FloatWidth::F64) => 9,
            Type::Float(FloatWidth::F16) => 10,
            Type::Float(FloatWidth::BF16) => 11,
            _ => return Operand::Constant(Constant::Bool(false)),
        };
        let slice = self.lower_operand(xs);
        let len = self.lower_operand(len);
        let kind = Operand::Constant(Constant::Int(kind, IntWidth::I32));
        self.emit_call(CallTarget("slice_sort".to_string()), vec![slice, len, kind], Type::Unit);
        Operand::Constant(Constant::Bool(true))
    }
}
