//! `Box<T>` and the owned trait objects `Box<dyn Trait>`, `Rc<dyn Trait>` and
//! `Arc<dyn Trait>` (spec §3 and §6).

use std::collections::HashMap;

use paco_diag::{Diagnostic, Reporter};
use paco_span::Span;
use paco_syntax::ast::Expr;

use crate::traits::Bound;
use crate::{FunctionContext, Program, Type, satisfies_bound};

/// The type that owns one value on the heap.
pub const BOX: &str = "Box";

/// The owning pointers a `dyn Trait` can stand behind.
pub(crate) const DYN_OWNERS: &[&str] = &[BOX, "Rc", "Arc"];

/// How an expression becomes a trait object, or a view of an array, where
/// one is expected.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CoercionKind {
    /// `&T` to `&dyn Trait`: the vtable joins the address.
    Borrow,
    /// `Box<T>`, `Rc<T>` or `Arc<T>` to the same pointer of `dyn Trait`.
    Owned,
    /// `&Box<dyn Trait>` to `&dyn Trait`: both words are already there.
    View,
    /// `&[T; N]` to `&[]T`: the length joins the address.
    Array,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Coercion {
    pub kind: CoercionKind,
    /// The trait, by the name `dyn` was written with; empty for an `Array`.
    pub trait_name: String,
    /// The type the expression has once coerced.
    pub target: Type,
}

/// An expression whose `Box`es the place it is used in looks through: it has
/// the type `raw`, and is used as what `boxes` layers of it hold.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SeeThrough {
    pub raw: Type,
    pub boxes: usize,
}

/// The pointer and the trait of a `Box<dyn Trait>`, `Rc<dyn Trait>` or
/// `Arc<dyn Trait>`.
pub fn dyn_owner(ty: &Type) -> Option<(&str, &str)> {
    let Type::Struct(owner, args) = ty else { return None };
    match args.as_slice() {
        [Type::Dyn(name)] if DYN_OWNERS.contains(&owner.as_str()) => Some((owner, name)),
        _ => None,
    }
}

/// `ty` with `boxes` layers of `Box` taken off, under its borrow if it is one.
fn peel(ty: &Type, boxes: usize) -> Type {
    match ty {
        Type::Borrow { mutable, ty } => Type::Borrow { mutable: *mutable, ty: Box::new(peel(ty, boxes)) },
        Type::Struct(_, args) if boxes > 0 => peel_owned(&args[0], boxes - 1),
        other => other.clone(),
    }
}

fn peel_owned(ty: &Type, boxes: usize) -> Type {
    if boxes == 0 { ty.clone() } else { peel(ty, boxes) }
}

impl Program {
    /// What the `Box` type `ty` holds, if it is one that has a size: nothing
    /// is known of a `dyn Trait` but its methods.
    pub(crate) fn boxed<'t>(&self, ty: &'t Type) -> Option<&'t Type> {
        match ty {
            Type::Struct(name, args) if name == BOX && self.prelude_types.contains(BOX) => {
                args.first().filter(|inner| !matches!(inner, Type::Dyn(_)))
            }
            _ => None,
        }
    }

    /// Whether a `dyn Trait` may be the argument of the type named `key`.
    pub(crate) fn owns_dyn(&self, key: &str) -> bool {
        DYN_OWNERS.contains(&key) && self.prelude_types.contains(key) && !self.own_types.contains(key)
    }

    /// Takes the boxes off `ty` (or off what it borrows) that `stop` does not
    /// want, and counts them.
    pub(crate) fn peel_while(&self, ty: &Type, stop: &mut dyn FnMut(&Type) -> bool) -> usize {
        match ty {
            Type::Borrow { ty, .. } => self.pointers(ty, false, stop),
            other => self.pointers(other, false, stop),
        }
    }

    /// How many `Box`es, and with `shared` also `Rc`s and `Arc`s, to take off
    /// `held` until `stop`.
    fn pointers(&self, mut held: &Type, shared: bool, stop: &mut dyn FnMut(&Type) -> bool) -> usize {
        let mut boxes = 0;
        while let Some(inner) = self.boxed(held).or_else(|| self.counted(held).filter(|_| shared)) {
            if stop(held) {
                break;
            }
            held = inner;
            boxes += 1;
        }
        boxes
    }

    /// Records that `expr`, of type `raw`, is used as what `boxes` of its
    /// boxes hold, and gives that type.
    pub(crate) fn see_through(&self, expr: &Expr, raw: Type, boxes: usize) -> Type {
        if boxes == 0 {
            return raw;
        }
        let ty = peel(&raw, boxes);
        self.see_through.borrow_mut().insert(expr, SeeThrough { raw, boxes });
        self.types.borrow_mut().insert(expr, ty.clone());
        ty
    }

    /// `expr` as the base of a field access: every box is looked through.
    pub(crate) fn see_through_all(&self, expr: &Expr, raw: Type) -> Type {
        let boxes = self.peel_while(&raw, &mut |_| false);
        self.see_through(expr, raw, boxes)
    }
}

/// `actual` as the borrow that `expected` asks for (spec §3): a `&Box<T>`, a
/// `&Rc<T>` or a `&Arc<T>` as a `&T`, and a `&mut Box<T>` as a `&mut T`. Anything else comes back unchanged.
pub(crate) fn unbox_to(
    expr: &Expr,
    expected: &Type,
    actual: Type,
    program: &Program,
    context: &FunctionContext<'_>,
) -> Type {
    let (Type::Borrow { mutable, ty: wanted }, Type::Borrow { mutable: actual_mutable, ty: held }) =
        (expected, &actual)
    else {
        return actual;
    };
    if mutable != actual_mutable {
        return actual;
    }
    let shared = !mutable;
    let pointers = match wanted.as_ref() {
        Type::Generic(_) | Type::Unknown | Type::Error => 0,
        Type::Dyn(name) => {
            program.pointers(held, shared, &mut |ty| satisfies_bound(ty, &program.dyn_bound(name), program, context))
        }
        wanted => {
            let depth = |ty: &Type| program.pointers(ty, shared, &mut |_| false);
            depth(held).saturating_sub(depth(wanted))
        }
    };
    program.see_through(expr, actual, pointers)
}

/// `actual`, the type of a call's argument `arg`, as the `&T` that `expected`
/// asks for where it is a `&mut T` (spec §3). Only a call lends the value and
/// gives it back; a variable or a field would keep the `&mut`.
pub(crate) fn lend_shared(arg: &Expr, expected: &Type, actual: Type, program: &Program) -> Type {
    match (expected, actual) {
        (Type::Borrow { mutable: false, .. }, Type::Borrow { mutable: true, ty }) => {
            let ty = Type::Borrow { mutable: false, ty };
            program.types.borrow_mut().insert(arg, ty.clone());
            ty
        }
        (_, actual) => actual,
    }
}

impl Program {
    pub(crate) fn dyn_bound(&self, trait_name: &str) -> Bound {
        Bound::plain(self.traits.get(trait_name).map_or(trait_name, |info| &info.id))
    }
}

/// `PACO-E0361`: a `dyn Trait` where a value of a known size is needed.
pub(crate) fn unsized_dyn(name: &str, span: Span) -> Diagnostic {
    Diagnostic::error(
        "PACO-E0361",
        span,
        format!("`dyn {name}` is only usable behind `&`, `&mut`, `Box`, `Rc` or `Arc`"),
    )
    .with_note("its size depends on the value's concrete type, known only at run time")
}

/// Reports a type parameter of `callee` that a call binds to a `dyn Trait`.
pub(crate) fn check_sized(substitutions: &HashMap<String, Type>, callee: &str, span: Span, reporter: &mut Reporter) {
    let mut unsized_params: Vec<_> = substitutions
        .iter()
        .filter_map(|(param, ty)| match ty {
            Type::Dyn(name) => Some((param, crate::display_name(name))),
            _ => None,
        })
        .collect();
    unsized_params.sort();
    if let Some((param, name)) = unsized_params.first() {
        reporter.push(unsized_dyn(name, span).with_note(format!("`{param}` of `{callee}` would be `dyn {name}` here")));
    }
}
