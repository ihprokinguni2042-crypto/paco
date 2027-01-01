//! How a closure captures each outer local its body names (spec §3,
//! "Closures"): in the weakest mode the body needs, or by value when the
//! closure is written with `move`.

use std::collections::HashMap;

use paco_resolve::LocalId;
use paco_syntax::ast::{self, Expr, UnaryOp, Visit};

use super::{Binding, FunctionContext, Program, Type, lookup, satisfies};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum CaptureMode {
    /// The value of a `Copy` local, copied when the closure is made.
    Copy,
    /// `&T`.
    Ref,
    /// `&mut T`.
    RefMut,
    /// Moved into the closure, which owns it.
    Move,
}

/// What a closure captures, in the order its body first names each local.
pub type Captures = Vec<(LocalId, CaptureMode)>;

/// What the body does with a place.
#[derive(Clone, Copy, Eq, PartialEq)]
enum Use {
    Value,
    Shared,
    Mutable,
}

/// The captures of a closure with this `body`, checked in `context`.
pub(crate) fn of_closure(body: &Expr, is_move: bool, program: &Program, context: &FunctionContext<'_>) -> Captures {
    let mut finder = Finder { program, context, order: Vec::new(), modes: HashMap::new() };
    finder.visit_expr(body);
    let Finder { order, modes, .. } = finder;
    order
        .into_iter()
        .map(|id| {
            let mode = match (modes[&id], is_move) {
                (_, true) if finder_copies(id, program, context) => CaptureMode::Copy,
                (_, true) => CaptureMode::Move,
                (mode, false) => mode,
            };
            (id, mode)
        })
        .collect()
}

fn captured<'c>(id: LocalId, context: &'c FunctionContext<'_>) -> Option<&'c Binding> {
    context.scopes[..context.captured_scopes].iter().rev().find_map(|scope| scope.get(&id))
}

fn is_mutable_borrow(ty: &Type) -> bool {
    matches!(ty, Type::Borrow { mutable: true, .. })
}

fn finder_copies(id: LocalId, program: &Program, context: &FunctionContext<'_>) -> bool {
    captured(id, context).is_some_and(|binding| satisfies(&binding.ty, "Copy", program, Some(context)))
}

/// Whether `expr` is the `self` of a method that borrows it, whose binding has
/// the type of what it borrows.
pub(crate) fn is_borrowed_self(expr: &Expr, context: &FunctionContext<'_>) -> bool {
    context.borrows_self && matches!(expr, Expr::Ident(name, _) if name == "self")
}

struct Finder<'a, 'c> {
    program: &'a Program,
    context: &'a FunctionContext<'c>,
    order: Vec<LocalId>,
    modes: HashMap<LocalId, CaptureMode>,
}

impl Finder<'_, '_> {
    fn note(&mut self, id: LocalId, mode: CaptureMode) {
        let known = self.modes.entry(id).or_insert_with(|| {
            self.order.push(id);
            mode
        });
        *known = (*known).max(mode);
    }

    fn type_of(&self, expr: &Expr) -> Option<Type> {
        self.program.types.borrow().get(expr).cloned()
    }

    fn local(&mut self, expr: &Expr, used: Use) {
        let Some(id) = self.program.locals.expr(expr) else { return };
        let Some(binding) = captured(id, self.context) else { return };
        let mode = if is_borrowed_self(expr, self.context) {
            // The local is the borrow itself: `&Self` copies, `&mut Self` does not.
            match (binding.mutable, used) {
                (false, _) => CaptureMode::Copy,
                (true, Use::Mutable) => CaptureMode::RefMut,
                (true, _) => CaptureMode::Ref,
            }
        } else {
            match used {
                Use::Mutable => CaptureMode::RefMut,
                Use::Value if finder_copies(id, self.program, self.context) => CaptureMode::Copy,
                Use::Value | Use::Shared => CaptureMode::Ref,
            }
        };
        self.note(id, mode);
    }

    /// What using a part of the value `base` gives in this way does to `base`:
    /// behind a shared borrow or a raw pointer, only the pointer is read.
    fn through(&self, base: &Expr, used: Use) -> Use {
        if self.program.seen_through.borrow().contains_key(base) {
            return Use::Shared;
        }
        match self.type_of(base) {
            Some(Type::Borrow { mutable: false, .. } | Type::RawPointer { .. }) => Use::Value,
            _ => used,
        }
    }

    fn place(&mut self, expr: &Expr, used: Use) {
        match expr {
            Expr::Ident(..) => self.local(expr, used),
            Expr::Field { base, .. } => self.place(base, self.through(base, used)),
            Expr::Index { base, index, .. } => {
                self.place(base, self.through(base, used));
                index.iter().for_each(|index| self.visit_expr(index));
            }
            Expr::Unary { op: UnaryOp::Deref, expr, .. } => self.place(expr, self.through(expr, used)),
            _ => self.visit_expr(expr),
        }
    }

    /// How a method call borrows the receiver `expr`, if it does.
    fn receiver_use(&self, expr: &Expr) -> Option<Use> {
        let by = self.program.receivers.borrow().get(expr).copied();
        by.map(|mutable| if mutable { Use::Mutable } else { Use::Shared })
    }
}

impl Visit for Finder<'_, '_> {
    fn visit_expr(&mut self, expr: &Expr) {
        match expr {
            // A `&mut` used as a value is reborrowed, or moved.
            Expr::Ident(..) => {
                let binding = lookup(self.program, &self.context.scopes, expr);
                let mutable = binding.is_some_and(|binding| {
                    is_mutable_borrow(&binding.ty) || binding.mutable && is_borrowed_self(expr, self.context)
                });
                self.local(expr, if mutable { Use::Mutable } else { Use::Value });
            }
            Expr::Field { .. } | Expr::Index { .. } | Expr::Unary { op: UnaryOp::Deref, .. } => {
                let mutable = self.type_of(expr).is_some_and(|ty| is_mutable_borrow(&ty));
                self.place(expr, if mutable { Use::Mutable } else { Use::Value });
            }
            Expr::Closure { .. } => {
                let nested = self.program.captures.borrow().get(expr).cloned();
                for (id, mode) in nested.unwrap_or_default() {
                    if captured(id, self.context).is_some() {
                        // Taking the value out is an error, reported where it is written.
                        self.note(id, if mode == CaptureMode::Move { CaptureMode::Ref } else { mode });
                    }
                }
            }
            Expr::Assign { target, value, .. } => {
                self.place(target, Use::Mutable);
                self.visit_expr(value);
            }
            Expr::Borrow { mutable, expr, .. } => {
                self.place(expr, if *mutable { Use::Mutable } else { Use::Shared });
            }
            Expr::MethodCall { receiver, args, .. } => {
                self.place(receiver, self.receiver_use(receiver).unwrap_or(Use::Value));
                args.iter().for_each(|arg| self.visit_expr(arg));
            }
            Expr::Call { callee, args, .. } => {
                match self.type_of(callee) {
                    _ if let Some(used) = self.receiver_use(callee) => self.place(callee, used),
                    Some(ty) if ty.is_exclusive_fn() => self.place(callee, Use::Mutable),
                    Some(Type::Fn(_, _, None, ..)) => self.place(callee, Use::Shared),
                    Some(Type::Borrow { mutable, .. }) => {
                        self.place(callee, if mutable { Use::Mutable } else { Use::Value });
                    }
                    _ => self.visit_expr(callee),
                }
                // `Trait::method(value)` borrows `value` as `value.method()` does.
                for arg in args {
                    match self.receiver_use(arg) {
                        Some(used) => self.place(arg, used),
                        None => self.visit_expr(arg),
                    }
                }
            }
            Expr::Match { scrutinee, arms, .. } => {
                let borrowed = self.program.borrowed_matches.borrow().get(scrutinee.as_ref()).copied();
                match borrowed {
                    Some(mutable) => self.place(scrutinee, if mutable { Use::Mutable } else { Use::Shared }),
                    None => self.visit_expr(scrutinee),
                }
                for arm in arms {
                    arm.guard.iter().for_each(|guard| self.visit_expr(guard));
                    self.visit_expr(&arm.body);
                }
            }
            _ => ast::walk_expr(self, expr),
        }
    }
}
