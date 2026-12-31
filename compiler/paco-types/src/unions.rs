//! `union`: C's overlapping fields (spec §18, "Unions").

use paco_diag::{Diagnostic, Reporter};
use paco_span::Span;
use paco_syntax::ast::{Expr, StructDecl};

use crate::{Program, Repr, Type, struct_repr};

fn error(span: Span, message: String) -> Diagnostic {
    Diagnostic::error("PACO-E0376", span, message)
}

impl Program {
    pub(crate) fn is_union(&self, ty: &Type) -> bool {
        self.reprs.of(ty).is_union
    }

    /// Whether every byte pattern a union leaves in a field of type `ty` can be
    /// copied out without a second owner of anything.
    fn fits_union(&self, ty: &Type) -> bool {
        match ty {
            Type::Error | Type::Unknown | Type::Int(_) | Type::Float(_) | Type::Bool | Type::RawPointer { .. } => true,
            Type::Fn(_, _, abi, ..) => abi.is_some(),
            Type::Array(args) => self.fits_union(&args[0]),
            Type::Struct(..) => self.reprs.of(ty).repr == Repr::C,
            _ => false,
        }
    }

    /// `PACO-E0376` for everything a union may not declare.
    pub(crate) fn check_union(&self, decl: &StructDecl, fields: &[(String, Type, Span)], reporter: &mut Reporter) {
        let name = &decl.name;
        if struct_repr(decl).is_ok_and(|spec| spec.repr != Repr::C) {
            let message = format!("the union `{name}` needs `#[repr(C)]`");
            reporter.push(error(decl.span, message).with_note(
                "a union exists to share memory with C; use an `enum` for a value that is one of several things",
            ));
        }
        if struct_repr(decl).is_ok_and(|spec| spec.packed) {
            reporter.push(error(decl.span, format!("the union `{name}` cannot be `packed`")));
        }
        if fields.is_empty() {
            reporter.push(error(decl.span, format!("the union `{name}` has no fields")));
        }
        for (field, ty, span) in fields {
            if !self.fits_union(ty) {
                let message = format!("field `{field}` of the union `{name}` has type `{}`", ty.name());
                reporter.push(error(*span, message).with_note(
                    "a field may be an integer, a float, `bool`, a raw pointer, an `extern \"C\" fn` pointer, a \
                     `#[repr(C)]` struct or union, or an array of one of these",
                ));
            }
        }
        if !decl.generics.is_empty() {
            reporter.push(error(decl.span, format!("the union `{name}` cannot have type parameters")));
        }
        let member = decl.methods.first().map(|method| method.span).or(decl.consts.first().map(|item| item.span));
        if let Some(span) = member.or((!decl.assoc_types.is_empty()).then_some(decl.span)) {
            reporter.push(error(span, format!("the union `{name}` can only declare fields")));
        }
        for attr in decl.attrs.iter().filter(|attr| attr.name == "derive") {
            let message = format!("the union `{name}` cannot derive a trait");
            reporter
                .push(error(attr.span, message).with_note("a union is always `Copy`, and satisfies no other trait"));
        }
    }

    /// A read of a field of the union `base`, which `infer_assign` may have
    /// said is a write.
    pub(crate) fn note_union_field(&self, base: &Expr, span: Span, in_unsafe: bool, reporter: &mut Reporter) {
        self.union_bases.borrow_mut().insert(base);
        if !self.union_writes.borrow().contains(base) {
            crate::require_unsafe(self, reporter, span, in_unsafe, "reading a field of a union");
        }
    }

    /// Records that `target` is assigned to: the fields on the way to it are
    /// not read.
    pub(crate) fn note_written(&self, target: &Expr) {
        let mut place = target;
        while let Expr::Field { base, .. } | Expr::Index { base, .. } = place {
            self.union_writes.borrow_mut().insert(base.as_ref());
            place = base;
        }
    }

    /// `PACO-E0302` for a pattern matched against a union.
    pub(crate) fn rejects_union(&self, ty: &Type, span: Span, reporter: &mut Reporter) -> bool {
        let subject = if let Type::Borrow { ty, .. } = ty { ty } else { ty };
        if !self.is_union(subject) {
            return false;
        }
        let message = format!("the union `{}` cannot be matched on: nothing says which field it holds", subject.name());
        reporter.push(
            Diagnostic::error("PACO-E0302", span, message)
                .with_note("read the field that says which one was written, in an `unsafe` block, and match on that"),
        );
        true
    }
}
