//! `todo()`: a place where the code is not written yet (spec §4 "Unfinished
//! code"). It has any type, and each one is reported with what belongs there.

use std::collections::BTreeMap;

use paco_diag::{Diagnostic, Reporter};
use paco_resolve::LocalId;
use paco_span::{NodeMap, Span};
use paco_syntax::ast::{Expr, Literal};

use crate::{FunctionContext, Program, Type, named, type_has_foreign_generic};

pub(crate) const TODO: &str = "todo";

/// How many names the note about the scope lists.
const MAX_NAMES: usize = 16;

/// A call of `todo`, as the last check of its function saw it.
pub(crate) struct Todo {
    span: Span,
    message: Option<String>,
    expected: Option<Type>,
    in_scope: Vec<(LocalId, String)>,
}

pub(crate) type Todos = NodeMap<Todo>;

/// Records the `todo(..)` that `call` is.
pub(crate) fn record(call: &Expr, args: &[Expr], span: Span, program: &Program, context: &FunctionContext<'_>) {
    let message = match args {
        [Expr::Literal(Literal::String(text), _)] => Some(text.clone()),
        _ => None,
    };
    let known = |ty: &Type| !type_has_foreign_generic(ty, &context.generics);
    let expected = named::peek_hint(call, context).filter(|ty| *ty != Type::Unknown && known(ty));
    let bindings = context.scopes.iter().flatten();
    let in_scope = bindings
        .map(|(id, binding)| {
            let borrow = match (context.borrows_self && id == &first_param(context), binding.mutable) {
                (false, _) => "",
                (true, false) => "&",
                (true, true) => "&mut ",
            };
            (*id, format!("{borrow}{}", type_name(&binding.ty)))
        })
        .collect();
    program.todos.borrow_mut().insert(call, Todo { span, message, expected, in_scope });
}

/// `self` is the first name a method binds.
fn first_param(context: &FunctionContext<'_>) -> LocalId {
    context.scopes.iter().flat_map(|scope| scope.keys()).min().copied().unwrap_or(LocalId(0))
}

/// Says what the place of `expr` needs, for each `todo()` that may give it.
pub(crate) fn expect(expr: &Expr, expected: &Type, program: &Program) {
    if program.todos.borrow().is_empty() {
        return;
    }
    match expr {
        Expr::Call { .. } => {
            if let Some(todo) = program.todos.borrow_mut().get_mut(expr) {
                todo.expected.get_or_insert_with(|| expected.clone());
            }
        }
        Expr::Block(block) | Expr::Unsafe(block, _) => {
            block.tail.iter().for_each(|tail| expect(tail, expected, program));
        }
        Expr::Comptime { expr, .. } => expect(expr, expected, program),
        Expr::If { then_branch, else_branch, .. } => {
            let branches = then_branch.tail.iter().chain(else_branch);
            branches.for_each(|branch| expect(branch, expected, program));
        }
        Expr::Match { arms, .. } => arms.iter().for_each(|arm| expect(&arm.body, expected, program)),
        _ => {}
    }
}

/// `PACO-L0004` for each `todo()` of the module.
pub(crate) fn report(program: &Program, reporter: &mut Reporter) {
    let todos = program.todos.borrow();
    if todos.is_empty() {
        return;
    }
    let names: BTreeMap<LocalId, &str> = program.locals.occurrences().map(|(name, _, id)| (id, name)).collect();
    for (_, todo) in todos.iter() {
        let message = match &todo.message {
            Some(message) => format!("not implemented yet: {message}"),
            None => "not implemented yet".to_string(),
        };
        let mut lint = Diagnostic::warning("PACO-L0004", todo.span, message);
        if let Some(message) = &todo.message {
            lint = lint.with_field("todo_message", message);
        }
        if let Some(expected) = &todo.expected {
            let expected = type_name(expected);
            lint = lint.with_note(format!("expected type: {expected}")).with_field("expected_type", expected);
        }
        // A name hides the ones declared before it.
        let mut visible: BTreeMap<&str, (LocalId, &str)> = BTreeMap::new();
        for (id, ty) in &todo.in_scope {
            let Some(name) = names.get(id).filter(|name| !name.starts_with(['$', '_'])) else { continue };
            let latest = visible.entry(name).or_insert((*id, ty));
            if latest.0 < *id {
                *latest = (*id, ty);
            }
        }
        let mut visible: Vec<_> = visible.into_iter().map(|(name, (id, ty))| (id, name, ty)).collect();
        visible.sort_unstable();
        if !visible.is_empty() {
            let more = if visible.len() > MAX_NAMES { ", ..." } else { "" };
            let listed: Vec<_> = visible.iter().take(MAX_NAMES).map(|(_, name, ty)| format!("{name}: {ty}")).collect();
            lint = lint.with_note(format!("in scope: {}{more}", listed.join(", ")));
        }
        reporter.push(lint);
    }
}

fn type_name(ty: &Type) -> String {
    match named::erase_anonymous(ty) {
        Type::Unit => "()".to_string(),
        ty => ty.name(),
    }
}
