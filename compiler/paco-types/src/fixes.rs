//! The repairs of common errors that come with their diagnostic.

use paco_diag::{Applicability, Diagnostic, Edit};
use paco_span::Span;
use paco_syntax::ast::{Expr, MatchArm};
use paco_syntax::parse::expr_span;

use crate::{FunctionContext, Program, Type, compatible, is_mutable_place, lookup, recorded_borrow};

/// The `let` to declare `mut` so that `place` can change: `None` when that
/// isn't enough, because a borrow is on the way.
pub(crate) fn named_at(place: &Expr, program: &Program, context: &FunctionContext<'_>) -> Option<(String, Span)> {
    match place {
        Expr::Ident(name, _) => {
            let binding = lookup(program, &context.scopes, place)?;
            Some((name.clone(), binding.named_at?))
        }
        Expr::Field { base, .. } | Expr::Index { base, .. } => {
            let is_borrow = match base.as_ref() {
                Expr::Ident(..) => matches!(lookup(program, &context.scopes, base)?.ty, Type::Borrow { .. }),
                _ => recorded_borrow(base, program).is_some(),
            };
            if is_borrow || program.seen_through.borrow().contains_key(base.as_ref()) {
                return None;
            }
            named_at(base, program, context)
        }
        _ => None,
    }
}

/// The `&` or `&mut` in front of an argument that has the type the parameter
/// borrows.
pub(crate) fn borrow(
    diagnostic: Diagnostic,
    arg: &Expr,
    expected: &Type,
    actual: &Type,
    program: &Program,
    context: &FunctionContext<'_>,
) -> Diagnostic {
    let Type::Borrow { mutable, ty } = expected else { return diagnostic };
    // `&` binds tighter than an operator, so an argument that has one gets no fix.
    let is_place = matches!(arg, Expr::Ident(..) | Expr::Field { .. } | Expr::Index { .. });
    let is_value =
        matches!(arg, Expr::Literal(..) | Expr::Call { .. } | Expr::MethodCall { .. } | Expr::AssociatedCall { .. });
    let fits = !matches!(actual, Type::Unknown | Type::Error | Type::Borrow { .. }) && compatible(ty, actual);
    if !(is_place || is_value && !*mutable) || !fits || *mutable && !is_mutable_place(arg, program, context) {
        return diagnostic;
    }
    let arg = expr_span(arg);
    let (applicability, text) =
        if *mutable { (Applicability::Review, "&mut ") } else { (Applicability::Mechanical, "&") };
    let edit = Edit::new(arg.with_range(arg.start(), arg.start()), text);
    diagnostic.with_fix(applicability, format!("insert `{}`", text.trim_end()), vec![edit])
}

/// An arm for each of the `missing` patterns, after the last one that is there.
pub(crate) fn missing_arms(diagnostic: Diagnostic, arms: &[MatchArm], missing: &[String]) -> Diagnostic {
    let Some(last) = arms.last() else { return diagnostic };
    let body = expr_span(&last.body);
    let text: String = missing.iter().map(|pattern| format!(",\n{pattern} => todo()")).collect();
    let title = if missing.len() == 1 { "add the missing arm" } else { "add the missing arms" };
    let edit = Edit::new(body.with_range(body.end(), body.end()), text);
    diagnostic.with_fix(Applicability::Placeholder, title, vec![edit])
}
