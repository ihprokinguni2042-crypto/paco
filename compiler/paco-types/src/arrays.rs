//! `[T; N]`: its literals, indexing, length, and the view `&[T; N]` gives
//! where a `&[]T` is expected (spec §3, "Arrays").

use std::collections::HashMap;

use paco_diag::{Diagnostic, Reporter};
use paco_span::Span;
use paco_syntax::ast::{Expr, Ty, UnaryOp};
use paco_syntax::lengths;
use paco_syntax::parse::expr_span;

use crate::boxes::{Coercion, CoercionKind};
use crate::traits::Bound;
use crate::{
    ConstExpr, Dim, DimOp, FunctionContext, FunctionSig, IntWidth, Program, Type, coerce, compatible, dim_type,
    infer_expr, is_untyped_literal, join_branch_types, mismatch_diagnostic, named, range_bound, range_problem, recache,
    resolve_against_expected, ty_span, type_has_foreign_generic,
};

/// The builtin that `Clone` of an array starts from: every byte zero, which
/// any element type can be dropped from or assigned over.
pub(crate) const ZEROED: &str = "array_of_zeros";

/// `array_of_zeros<T, N>() -> [T; N]`.
pub(crate) fn zeroed_signature() -> FunctionSig {
    FunctionSig {
        generics: vec!["T".to_string(), "N".to_string()],
        written: crate::Spelling::default(),
        params: Vec::new(),
        body_params: Vec::new(),
        return_ty: Type::array(Type::Generic("T".to_string()), Type::Generic("N".to_string())),
        receiver: None,
        requires_unsafe: false,
        requires_comptime: false,
        extern_abi: None,
    }
}

/// The value of a length, unless a parameter still stands in it.
pub(crate) fn known_len(len: &Type) -> Option<i64> {
    match len {
        Type::Dim(Dim::Const(expr)) => expr.as_lit(),
        _ => None,
    }
}

/// The length a declaration that already type-checked writes, over its const
/// `generics`.
pub fn written_len(len: &Ty, generics: &[String]) -> Type {
    let param = |name: &str| generics.iter().any(|own| own == name).then(|| ConstExpr::param(name));
    let known = match len {
        Ty::Path(path, _) if generics.contains(&path[0]) => return Type::Generic(path[0].clone()),
        Ty::Const(expr, _) => written_const(expr, &param),
        _ => None,
    };
    known.map_or(Type::Dim(Dim::Dyn), |expr| dim_type(Dim::Const(expr)))
}

fn written_const(expr: &Expr, param: &dyn Fn(&str) -> Option<ConstExpr>) -> Option<ConstExpr> {
    match expr {
        Expr::Ident(name, _) => param(name),
        Expr::Unary { op: UnaryOp::Neg, expr, .. } => Some(ConstExpr::neg(&written_const(expr, param)?)),
        Expr::Binary { op, left, right, .. } => {
            let op = DimOp::of(*op)?;
            Some(ConstExpr::binary(op, &written_const(left, param)?, &written_const(right, param)?))
        }
        _ => lengths::value(expr, &|_| None).map(ConstExpr::lit),
    }
}

impl Program {
    /// The length of an array type or literal: a constant that is not
    /// negative, or an expression over const generic parameters.
    pub(crate) fn array_len(&self, len: &Ty, generics: &HashMap<String, Type>, reporter: &mut Reporter) -> Type {
        let invalid = |found: &str, reporter: &mut Reporter| {
            let message = format!("an array's length must be a constant `i64` that is not negative, found {found}");
            reporter.push(Diagnostic::error("PACO-E0338", ty_span(len), message));
            Type::Error
        };
        match len {
            Ty::DynDim(_) => return invalid("`Dyn`", reporter),
            Ty::Path(path, _) if !generics.contains_key(&path[0]) => {
                return invalid(&format!("`{}`", path[0]), reporter);
            }
            _ => {}
        }
        let resolved = self.const_arg_from_ast(len, generics, reporter);
        if named::is_symbolic(&resolved) {
            return invalid(&format!("`{}`, which is known only at run time", resolved.name()), reporter);
        }
        match known_len(&resolved) {
            Some(value) if value < 0 => {
                let message = format!("an array's length cannot be negative, found `{value}`");
                reporter.push(Diagnostic::error("PACO-E0338", ty_span(len), message));
                Type::Error
            }
            _ => resolved,
        }
    }
}

/// The element type the context expects of an array literal: a `&[]T` is
/// expected of its borrow as well as a `&[T; N]`.
fn expected_elem(array: &Expr, context: &FunctionContext<'_>) -> Option<Type> {
    match named::peek_hint(array, context)? {
        Type::Array(mut args) => Some(args.swap_remove(0)),
        Type::Slice(elem) => Some(*elem),
        _ => None,
    }
}

/// `value` as an element of type `elem`, when one is expected.
fn infer_elem(
    value: &Expr,
    elem: Option<&Type>,
    program: &Program,
    context: &mut FunctionContext<'_>,
    reporter: &mut Reporter,
) -> Type {
    let Some(elem) = elem else { return infer_expr(value, program, context, reporter) };
    if !type_has_foreign_generic(elem, &context.generics) {
        named::set_hint(value, elem.clone(), context);
    }
    let actual = infer_expr(value, program, context, reporter);
    let actual = resolve_against_expected(elem, actual, context);
    recache(program, value, &actual);
    coerce(value, elem, actual, program, context, reporter)
}

/// `[a, b, c]`: the elements have one type. A literal takes it from the ones
/// that say theirs.
pub(crate) fn infer_literal(
    array: &Expr,
    items: &[Expr],
    span: Span,
    program: &Program,
    context: &mut FunctionContext<'_>,
    reporter: &mut Reporter,
) -> Type {
    let len = Type::Dim(Dim::Const(ConstExpr::lit(items.len() as i64)));
    let expected = expected_elem(array, context);
    if items.is_empty() {
        return match expected {
            Some(elem) => Type::array(elem, len),
            None => {
                let message = "cannot infer the element type of `[]`; add a type annotation";
                reporter.push(
                    Diagnostic::error("PACO-E0360", span, message)
                        .with_note("an array that may grow is a `Vec`: `Vec::new()`"),
                );
                Type::Error
            }
        };
    }
    let mut order: Vec<&Expr> = items.iter().collect();
    order.sort_by_key(|item| is_untyped_literal(item));
    let mut elem = expected.clone();
    let mut failed = false;
    for item in order {
        let actual = infer_elem(item, elem.as_ref(), program, context, reporter);
        failed |= actual == Type::Error;
        let Some(known) = &elem else {
            elem = Some(actual);
            continue;
        };
        match join_branch_types(known, &actual, &context.generics) {
            Some(joined) => elem = Some(joined),
            None => {
                let prefix = if expected.is_some() { "" } else { "the elements of an array have one type: " };
                reporter.push(mismatch_diagnostic(expr_span(item), prefix, known, &actual));
                failed = true;
            }
        }
    }
    let Some(elem) = elem.filter(|_| !failed) else { return Type::Error };
    let ty = Type::array(elem, len);
    recache(program, array, &ty);
    ty
}

/// `[value; N]`: `value` is evaluated once and copied `N` times.
pub(crate) fn infer_repeat(
    array: &Expr,
    value: &Expr,
    len: &Ty,
    program: &Program,
    context: &mut FunctionContext<'_>,
    reporter: &mut Reporter,
) -> Type {
    let expected = expected_elem(array, context);
    let elem = infer_elem(value, expected.as_ref(), program, context, reporter);
    let len = program.array_len(len, &context.generics, reporter);
    if elem == Type::Error || len == Type::Error {
        return Type::Error;
    }
    if let Some(expected) = expected.filter(|expected| !compatible(&elem, expected)) {
        reporter.push(mismatch_diagnostic(expr_span(value), "", &expected, &elem));
        return Type::Error;
    }
    if program.unmet(&elem, &Bound::plain("Copy"), Some(context)).is_err() {
        let message = format!("`[value; N]` copies its value, and `{}` does not satisfy `Copy`", elem.name());
        reporter.push(
            Diagnostic::error("PACO-E0340", expr_span(value), message)
                .with_note("write each element, or build the values in a `Vec`"),
        );
        return Type::Error;
    }
    Type::array(elem, len)
}

/// The type of `array[index]`, where `array` holds `len` of `elem`. A range,
/// written after a `&` or `&mut`, gives the `[]T` it is a view of.
pub(crate) fn check_index(
    (elem, len): (&Type, &Type),
    index: &[Expr],
    index_tys: &[Type],
    borrowed: bool,
    span: Span,
    reporter: &mut Reporter,
) -> Type {
    let problem = match index_tys {
        [Type::Error | Type::Unknown] => return Type::Error,
        [ty] => match range_bound(ty) {
            Some(bound) => match range_problem(bound, ty, borrowed) {
                None => return Type::Slice(Box::new(elem.clone())),
                Some(problem) => problem,
            },
            None if !compatible(ty, &Type::Int(IntWidth::I64)) => {
                format!("array index must be `i64`, found {}", ty.name())
            }
            None => {
                let outside = known_len(len)
                    .zip(lengths::value(&index[0], &|_| None))
                    .filter(|(len, index)| !(0..*len).contains(index));
                let Some((len, index)) = outside else { return elem.clone() };
                format!("index out of bounds: the length is {len} but the index is {index}")
            }
        },
        _ => format!("`[T; N]` indexing takes exactly one index, found {}", index_tys.len()),
    };
    reporter.push(Diagnostic::error("PACO-E0331", span, problem));
    Type::Error
}

/// `actual` as the `&[]T` or `&mut []T` that `expected` asks for, when it is
/// a borrow of an array: `expr` is recorded for code generation to make the
/// view.
pub(crate) fn view(expr: &Expr, expected: &Type, actual: Type, program: &Program) -> Type {
    let (Type::Borrow { mutable: wanted, ty: view }, Type::Borrow { mutable, ty: array }) = (expected, &actual) else {
        return actual;
    };
    let (Type::Slice(_), Some((elem, _))) = (view.as_ref(), array.as_array()) else { return actual };
    if wanted != mutable {
        return actual;
    }
    let target = Type::Borrow { mutable: *mutable, ty: Box::new(Type::Slice(Box::new(elem.clone()))) };
    let coercion = Coercion { kind: CoercionKind::Array, trait_name: String::new(), target: target.clone() };
    program.coercions.borrow_mut().insert(expr, coercion);
    target
}
