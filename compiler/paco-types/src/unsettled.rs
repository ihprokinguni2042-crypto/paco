//! Values whose type nothing decides, such as `None;` or `Vec::new().len()`.
//! One in a `let` is reported at the `let` (`solve_open_lets`).

use std::collections::HashMap;

use paco_diag::{Diagnostic, Reporter};
use paco_syntax::ast::{Block, Expr, Visit, walk_block, walk_expr};
use paco_syntax::parse::expr_span;

use crate::{Program, Type, substitute_generics, unbound_generics};

/// Reports the innermost expressions of a checked body that still have a type
/// parameter of something they call.
pub(crate) fn report(body: &Block, generics: &HashMap<String, Type>, program: &Program, reporter: &mut Reporter) {
    walk_block(&mut Unsettled { generics, program, reporter }, body);
}

struct Unsettled<'a> {
    generics: &'a HashMap<String, Type>,
    program: &'a Program,
    reporter: &'a mut Reporter,
}

impl Visit for Unsettled<'_> {
    fn visit_expr(&mut self, expr: &Expr) {
        let reported = self.reporter.diagnostics().len();
        walk_expr(self, expr);
        if self.reporter.diagnostics().len() > reported {
            return;
        }
        let Some(ty) = self.program.types.borrow().get(expr).cloned() else { return };
        let mut unknown = Vec::new();
        unbound_generics(&ty, self.generics, self.program, &mut unknown);
        if unknown.is_empty() {
            return;
        }
        let blanks = unknown.into_iter().map(|name| (name, Type::Generic("_".to_string()))).collect();
        self.reporter.push(Diagnostic::error(
            "PACO-E0360",
            expr_span(expr),
            format!(
                "cannot infer the type of this value (`{}`); bind it with a type annotation first",
                substitute_generics(&ty, &blanks).name()
            ),
        ));
    }
}
