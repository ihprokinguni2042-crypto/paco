//! Symbolic dimensions after type checking: every dimension known only at
//! run time is `Dyn` in an instance's key, and its value travels as a hidden
//! leading `i64` argument.

use std::collections::HashMap;

use paco_syntax::ast::{FnDecl, GenericParam, GenericParamKind};
use paco_types::{ConstExpr, Dim, DimOp, Factor, IntWidth, Type};

use crate::body::{BinOp, Constant, Operand};

/// A hidden argument: the dimension at `args[arg]`, or at element `item` of
/// the pack there.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Slot {
    pub arg: usize,
    pub item: Option<usize>,
}

fn kinds<'p>(owner: &'p [GenericParam], own: Option<&'p FnDecl>) -> Vec<&'p GenericParamKind> {
    owner
        .iter()
        .chain(own.map_or(&[][..], |function| &function.generics[..]))
        .filter(|param| param.takes_argument())
        .map(|param| &param.kind)
        .collect()
}

/// The type arguments an instance is keyed by: symbolic dimensions and every
/// `dim` parameter collapse to `Dyn`.
pub fn instance_args(owner: &[GenericParam], own: Option<&FnDecl>, args: &[Type]) -> Vec<Type> {
    let kinds = kinds(owner, own);
    args.iter()
        .enumerate()
        .map(|(index, arg)| match kinds.get(index) {
            Some(GenericParamKind::Dim) => Type::Dim(Dim::Dyn),
            _ => paco_types::erase_symbolic(arg),
        })
        .collect()
}

/// Where an instance keyed by `args` takes hidden dimension arguments: each
/// `dim` parameter, and each `const` position bound to `Dyn`. A `drop`
/// method takes none, since its callers are generated.
pub fn hidden_slots(owner: &[GenericParam], own: Option<&FnDecl>, args: &[Type]) -> Vec<Slot> {
    if own.is_some_and(|function| {
        paco_syntax::ast::base_method_name(&function.name) == "drop" && function.params.len() == 1
    }) {
        return Vec::new();
    }
    let kinds = kinds(owner, own);
    let mut slots = Vec::new();
    for (arg, (kind, ty)) in kinds.iter().zip(args).enumerate() {
        match (kind, ty) {
            (GenericParamKind::Dim, _) | (GenericParamKind::Const(_), Type::Dim(Dim::Dyn)) => {
                slots.push(Slot { arg, item: None })
            }
            (GenericParamKind::ConstPack(_), Type::Pack(items)) => {
                for (item, element) in items.iter().enumerate() {
                    if *element == Type::Dim(Dim::Dyn) {
                        slots.push(Slot { arg, item: Some(item) });
                    }
                }
            }
            _ => {}
        }
    }
    slots
}

pub fn slot_type(args: &[Type], slot: Slot) -> Type {
    match (args.get(slot.arg), slot.item) {
        (Some(Type::Pack(items)), Some(item)) => items.get(item).cloned().unwrap_or(Type::Dim(Dim::Dyn)),
        (Some(ty), None) => ty.clone(),
        _ => Type::Dim(Dim::Dyn),
    }
}

pub fn with_slot(args: &mut [Type], slot: Slot, ty: Type) {
    match (args.get_mut(slot.arg), slot.item) {
        (Some(Type::Pack(items)), Some(item)) => items[item] = ty,
        (Some(arg), None) => *arg = ty,
        _ => {}
    }
}

/// The name the parameter behind `slot` has, for messages and hidden names.
pub fn slot_name(owner: &[GenericParam], own: Option<&FnDecl>, slot: Slot) -> String {
    owner
        .iter()
        .chain(own.map_or(&[][..], |function| &function.generics[..]))
        .filter(|param| param.takes_argument())
        .nth(slot.arg)
        .map_or_else(|| "D".to_string(), |param| param.name.clone())
}

/// The name that [`open`] gives the dimension at `index`.
pub fn opened_name(index: usize) -> String {
    format!("{index}@")
}

/// `ty` with a name in place of each `Dyn`, and all its dimensions in order.
/// Two types that differ only in which dimensions are known have as many.
pub fn open(ty: &Type) -> (Type, Vec<Type>) {
    fn all(items: &[Type], dims: &mut Vec<Type>) -> Vec<Type> {
        items.iter().map(|item| walk(item, dims)).collect()
    }
    fn walk(ty: &Type, dims: &mut Vec<Type>) -> Type {
        match ty {
            Type::Dim(dim) => {
                let opened = match dim {
                    Dim::Dyn => Type::Generic(opened_name(dims.len())),
                    Dim::Const(_) => ty.clone(),
                };
                dims.push(opened.clone());
                opened
            }
            Type::Struct(name, items) => Type::Struct(name.clone(), all(items, dims)),
            Type::Enum(name, items) => Type::Enum(name.clone(), all(items, dims)),
            Type::Tuple(items) => Type::Tuple(all(items, dims)),
            Type::Array(items) => Type::Array(all(items, dims)),
            Type::Pack(items) => Type::Pack(all(items, dims)),
            Type::Slice(ty) => Type::Slice(Box::new(walk(ty, dims))),
            Type::Borrow { mutable, ty } => Type::Borrow { mutable: *mutable, ty: Box::new(walk(ty, dims)) },
            Type::RawPointer { mutable, ty } => Type::RawPointer { mutable: *mutable, ty: Box::new(walk(ty, dims)) },
            Type::Fn(params, result, abi, is_unsafe, is_move) => {
                let params = all(params, dims);
                Type::Fn(params, Box::new(walk(result, dims)), abi.clone(), *is_unsafe, *is_move)
            }
            other => other.clone(),
        }
    }
    let mut dims = Vec::new();
    (walk(ty, &mut dims), dims)
}

/// What `named` has where `template`, the same type, has each name.
pub fn bind(template: &Type, named: &Type) -> HashMap<String, Type> {
    fn walk(template: &Type, named: &Type, found: &mut HashMap<String, Type>) {
        match (template, named) {
            (Type::Generic(name), _) => {
                found.entry(name.clone()).or_insert_with(|| named.clone());
            }
            (Type::Struct(_, left), Type::Struct(_, right))
            | (Type::Enum(_, left), Type::Enum(_, right))
            | (Type::Tuple(left), Type::Tuple(right))
            | (Type::Array(left), Type::Array(right))
            | (Type::Pack(left), Type::Pack(right)) => {
                left.iter().zip(right).for_each(|(left, right)| walk(left, right, found))
            }
            (Type::Slice(left), Type::Slice(right))
            | (Type::Borrow { ty: left, .. }, Type::Borrow { ty: right, .. })
            | (Type::RawPointer { ty: left, .. }, Type::RawPointer { ty: right, .. }) => walk(left, right, found),
            (Type::Fn(left, left_result, ..), Type::Fn(right, right_result, ..)) => {
                left.iter().zip(right).for_each(|(left, right)| walk(left, right, found));
                walk(left_result, right_result, found);
            }
            _ => {}
        }
    }
    let mut found = HashMap::new();
    walk(template, named, &mut found);
    found
}

/// What writes the code that computes a dimension: the lowering of a function
/// or the transform that makes its gradient.
pub(crate) trait Emit {
    fn binary(&mut self, op: BinOp, left: Operand, right: Operand, ty: Type) -> Operand;
    fn panic_if(&mut self, condition: Operand, message: &str);
}

fn int(value: i64) -> Operand {
    Operand::Constant(Constant::Int(value, IntWidth::I64))
}

/// The value of `expr`, the dimension `what`, where `value` gives that of
/// each name.
pub(crate) fn eval_dim<E: Emit>(
    emit: &mut E,
    expr: &ConstExpr,
    what: &str,
    value: &mut dyn FnMut(&mut E, &str) -> Operand,
) -> Operand {
    let message = format!("dimension `{what}` = `{expr}` overflows i64 or divides by zero");
    let mut total = int(0);
    for (coefficient, factors) in expr.terms() {
        let mut term = int(coefficient);
        for (factor, exponent) in factors {
            let factor = match factor {
                Factor::Name(name) => value(emit, name),
                Factor::Opaque(op, left, right) => {
                    let left = eval_dim(emit, &left, what, value);
                    let right = eval_dim(emit, &right, what, value);
                    checked(emit, op, left, right, &message)
                }
            };
            for _ in 0..exponent {
                term = checked(emit, DimOp::Mul, term, factor.clone(), &message);
            }
        }
        total = checked(emit, DimOp::Add, total, term, &message);
    }
    let negative = emit.binary(BinOp::Lt, total.clone(), int(0), Type::Bool);
    emit.panic_if(negative, &format!("dimension `{what}` = `{expr}` is negative"));
    total
}

/// `left op right` on `i64`, panicking with `message` instead of
/// overflowing or dividing by zero, in every profile.
fn checked<E: Emit>(emit: &mut E, op: DimOp, left: Operand, right: Operand, message: &str) -> Operand {
    let mut compare = |op, left, right| emit.binary(op, left, right, Type::Bool);
    let overflow = match op {
        DimOp::Add => compare(BinOp::AddOverflows, left.clone(), right.clone()),
        DimOp::Sub => compare(BinOp::SubOverflows, left.clone(), right.clone()),
        DimOp::Mul => compare(BinOp::MulOverflows, left.clone(), right.clone()),
        DimOp::Div | DimOp::Rem => {
            let zero = compare(BinOp::Eq, right.clone(), int(0));
            let is_min = compare(BinOp::Eq, left.clone(), int(i64::MIN));
            let minus_one = compare(BinOp::Eq, right.clone(), int(-1));
            let wraps = compare(BinOp::And, is_min, minus_one);
            compare(BinOp::Or, zero, wraps)
        }
    };
    emit.panic_if(overflow, message);
    let op = match op {
        DimOp::Add => BinOp::Add,
        DimOp::Sub => BinOp::Sub,
        DimOp::Mul => BinOp::Mul,
        DimOp::Div => BinOp::Div,
        DimOp::Rem => BinOp::Rem,
    };
    emit.binary(op, left, right, Type::Int(IntWidth::I64))
}
