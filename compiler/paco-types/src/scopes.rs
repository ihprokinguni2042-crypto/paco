//! Closures written in a call of `scope` or `Scope::spawn` (spec §8, "Scopes,
//! limits and cancellation"), which may borrow what outlives the scope.

use paco_diag::{Diagnostic, Reporter};
use paco_span::Span;
use paco_syntax::ast::Expr;

use super::{FunctionContext, Program, Type, infer_expr, scratch_types, strip_borrows};

const SCOPE: &str = "Scope";

/// Whether `ty` is what `scope` lends its closure. The borrow checker follows
/// the closure's result to what it borrows, which outlives the scope.
pub(super) fn is_lent_scope(ty: &Type) -> bool {
    matches!(ty, Type::Borrow { ty, .. } if matches!(ty.as_ref(), Type::Struct(name, _) if name == SCOPE))
}

/// What a closure is given to, in the call it is written in.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ScopeRole {
    /// `scope(|s| ..)`, which runs it once and returns after all its tasks.
    Body,
    /// `s.spawn(|| ..)`: a task that ends before the `scope` call does.
    Task,
}

impl Program {
    /// Records the closure in `args` when `name` is the prelude's `scope`.
    pub(super) fn note_scope_body(&self, name: &str, args: &[Expr]) {
        if name == "scope" && !self.own_functions.contains(name) {
            self.note_role(args, ScopeRole::Body);
        }
    }

    fn note_role(&self, args: &[Expr], role: ScopeRole) {
        if let [closure @ Expr::Closure { .. }] = args {
            self.scope_roles.borrow_mut().insert(std::ptr::from_ref(closure), role);
        }
    }

    /// Whether `closure` is one that `scope` calls, whose result the borrow
    /// checker follows to what it borrows.
    pub(super) fn is_scope_body(&self, closure: &Expr) -> bool {
        self.role_of(closure) == Some(ScopeRole::Body)
    }

    /// Whether `closure` becomes a task of a `Scope`, which moves its
    /// environment into the task: its type is `move fn` whatever it borrows.
    pub(super) fn is_scoped_task(&self, closure: &Expr) -> bool {
        self.role_of(closure) == Some(ScopeRole::Task)
    }

    fn role_of(&self, closure: &Expr) -> Option<ScopeRole> {
        self.scope_roles.borrow().get(&std::ptr::from_ref(closure)).copied()
    }
}

/// `receiver.method(args)` when that is `Scope::spawn`: records a closure
/// written there, and gives the type of a call whose argument is another `fn`
/// value, which may borrow from anywhere.
pub(super) fn check_spawn(
    receiver_ty: &Type,
    method: &str,
    args: &[Expr],
    span: Span,
    program: &Program,
    context: &mut FunctionContext<'_>,
    reporter: &mut Reporter,
) -> Option<Type> {
    let is_scope = matches!(strip_borrows(receiver_ty), Type::Struct(name, _) if name == SCOPE);
    if method != "spawn" || !is_scope || program.own_types.contains(SCOPE) {
        return None;
    }
    program.note_role(args, ScopeRole::Task);
    let [work] = args else { return None };
    if matches!(work, Expr::Closure { .. }) {
        return None;
    }
    match scratch_types(args, program, context).pop() {
        Some(Type::Fn(params, _, None, _, false)) if params.is_empty() => {}
        _ => return None,
    }
    let Type::Fn(_, result, ..) = infer_expr(work, program, context, reporter) else { return Some(Type::Error) };
    let message = "a `fn` value cannot cross into another task: it may borrow what it captured";
    reporter.push(Diagnostic::error("PACO-E0505", span, message.to_string()).with_note(
        "write the closure in the call, where the compiler sees what it borrows, or declare the value `move fn(..)`",
    ));
    Some(Type::Struct("ScopedHandle".to_string(), vec![*result]))
}
