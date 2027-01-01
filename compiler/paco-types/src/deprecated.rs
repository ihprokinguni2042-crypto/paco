//! `#[deprecated("why")]` and `#[deprecated(replace = "name")]`, and the lint
//! that reports each use of an item that has one (spec §13).

use std::collections::HashMap;

use paco_diag::{Applicability, Diagnostic, Edit, Reporter};
use paco_span::Span;
use paco_syntax::ast::{
    self, Attribute, AttributeArg, ConstDecl, Expr, FnDecl, Item, Literal, Module, MutVisit, Pat, Ty, Visit,
};
use paco_syntax::fmt::format_ty;

use crate::{Program, Type, strip_borrows};

pub(crate) const DEPRECATED: &str = "deprecated";

#[derive(Clone, Default)]
struct Advice {
    text: Option<String>,
    /// The name to write instead.
    replacement: Option<String>,
}

/// The advice of an item's `#[deprecated]`, or what is wrong with it.
fn advice(attrs: &[Attribute]) -> Option<Result<Advice, Span>> {
    let attr = attrs.iter().find(|attr| attr.name == DEPRECATED)?;
    let mut advice = Advice::default();
    for arg in &attr.args {
        match arg {
            AttributeArg::Literal(Literal::String(text), _) if advice.text.is_none() => {
                advice.text = Some(text.clone());
            }
            AttributeArg::AssignLiteral(key, Literal::String(name), span)
                if key == "replace" && advice.replacement.is_none() =>
            {
                let starts_a_name = name.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_');
                if !starts_a_name || !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                    return Some(Err(*span));
                }
                advice.replacement = Some(name.clone());
            }
            _ => return Some(Err(attr.span)),
        }
    }
    Some(if attr.args.is_empty() { Err(attr.span) } else { Ok(advice) })
}

/// Reports each `#[deprecated]` of `module` that gives no advice, or is on
/// something whose uses the lint doesn't follow.
pub(crate) fn check_attributes(module: &Module, reporter: &mut Reporter) {
    let mut check = |attrs: &[Attribute], allowed: bool| {
        let span = match advice(attrs) {
            Some(Err(span)) => span,
            Some(Ok(_)) if !allowed => attrs.iter().find(|attr| attr.name == DEPRECATED).expect("it has advice").span,
            _ => return,
        };
        let message = if allowed {
            "`#[deprecated]` needs a text or the name that replaces the item"
        } else {
            "`#[deprecated]` goes on a function, a method, a constant, a type or a trait"
        };
        reporter.push(
            Diagnostic::error("PACO-E0385", span, message)
                .with_note("write `#[deprecated(\"why\")]` or `#[deprecated(replace = \"new_name\")]`"),
        );
    };
    for item in &module.items {
        match item {
            Item::Fn(function) => check(&function.attrs, true),
            Item::Const(constant) => check(&constant.attrs, true),
            Item::Struct(decl) => {
                check(&decl.attrs, true);
                decl.fields.iter().for_each(|field| check(&field.attrs, false));
            }
            Item::Enum(decl) => {
                check(&decl.attrs, true);
                decl.variants.iter().for_each(|variant| check(&variant.attrs, false));
            }
            Item::Trait(decl) => check(&decl.attrs, true),
            Item::Methods(block) => check(&block.attrs, false),
            Item::Extern(block) => {
                check(&block.attrs, false);
                block.functions.iter().for_each(|function| check(&function.attrs, true));
            }
            Item::Use(_) => {}
        }
        if let Some((_, methods, consts)) = members(item) {
            methods.iter().for_each(|method| check(&method.attrs, true));
            consts.iter().for_each(|constant| check(&constant.attrs, true));
        }
    }
}

/// The type that `item` gives members to, and those members.
fn members(item: &Item) -> Option<(String, &[FnDecl], &[ConstDecl])> {
    match item {
        Item::Struct(decl) => Some((decl.name.clone(), &decl.methods, &decl.consts)),
        Item::Enum(decl) => Some((decl.name.clone(), &decl.methods, &decl.consts)),
        Item::Methods(block) => Some((owner_of_ty(&block.target), &block.methods, &block.consts)),
        _ => None,
    }
}

const SLICE: &str = "[]";

/// The name `ty`'s members are found under. Every type of a program has a
/// name of its own by now, so the module isn't part of it.
fn owner_of_ty(ty: &Ty) -> String {
    match ty {
        Ty::Path(path, _) | Ty::Generic { path, .. } => path.last().cloned().unwrap_or_default(),
        Ty::Slice(..) => SLICE.to_string(),
        _ => format_ty(ty),
    }
}

fn owner_of_type(ty: &Type) -> String {
    match ty {
        Type::Struct(name, _) | Type::Enum(name, _) => name.rsplit("::").next().unwrap_or(name).to_string(),
        Type::Slice(_) => SLICE.to_string(),
        _ => ty.name(),
    }
}

/// Every deprecated item a module can name.
#[derive(Default)]
struct Items {
    /// Functions, constants, types and traits, by the path that names them.
    named: HashMap<String, Advice>,
    /// Methods and constants of a type, by its name and theirs.
    members: HashMap<(String, String), Advice>,
}

impl Items {
    fn collect(&mut self, qualifier: &str, module: &Module) {
        for item in &module.items {
            let (name, attrs) = match item {
                Item::Fn(function) => (&function.name, &function.attrs),
                Item::Const(constant) => (&constant.name, &constant.attrs),
                Item::Struct(decl) => (&decl.name, &decl.attrs),
                Item::Enum(decl) => (&decl.name, &decl.attrs),
                Item::Trait(decl) => (&decl.name, &decl.attrs),
                Item::Extern(block) => {
                    block.functions.iter().for_each(|function| self.name(qualifier, &function.name, &function.attrs));
                    continue;
                }
                Item::Methods(_) | Item::Use(_) => continue,
            };
            self.name(qualifier, name, attrs);
        }
        for (owner, methods, consts) in module.items.iter().filter_map(members) {
            let methods = methods.iter().map(|method| (ast::base_method_name(&method.name), &method.attrs));
            for (name, attrs) in methods.chain(consts.iter().map(|constant| (constant.name.as_str(), &constant.attrs)))
            {
                if let Some(Ok(advice)) = advice(attrs) {
                    self.members.insert((owner.clone(), name.to_string()), advice);
                }
            }
        }
    }

    /// The module's own items come last and hide the prelude's.
    fn name(&mut self, qualifier: &str, name: &str, attrs: &[Attribute]) {
        let key = if qualifier.is_empty() { name.to_string() } else { format!("{qualifier}::{name}") };
        match advice(attrs) {
            Some(Ok(advice)) => self.named.insert(key, advice),
            _ => self.named.remove(&key),
        };
    }

    fn member(&self, owner: String, name: &str) -> Option<&Advice> {
        self.members.get(&(owner, name.to_string()))
    }
}

/// `PACO-L0005` for each use in `module` of an item that is deprecated, there
/// or in a module it imports.
pub(crate) fn uses(module: &Module, imports: &[(String, &Module)], program: &Program) -> Vec<Diagnostic> {
    let mut items = Items::default();
    imports.iter().for_each(|(qualifier, imported)| items.collect(qualifier, imported));
    items.collect("", module);
    if items.named.is_empty() && items.members.is_empty() {
        return Vec::new();
    }
    let mut receivers = Receivers { program, owners: HashMap::new() };
    receivers.visit_module(module);
    // Only a mutable visitor goes into types and patterns.
    let mut module = module.clone();
    let locals = paco_resolve::resolve_locals([&module]);
    let mut finder = Finder { items, receivers: receivers.owners, locals, owner: None, found: Vec::new() };
    finder.visit_module_mut(&mut module);
    finder.found
}

/// The type each method call finds its method on, by where the method's name is.
struct Receivers<'a> {
    program: &'a Program,
    owners: HashMap<Span, String>,
}

impl Visit for Receivers<'_> {
    fn visit_expr(&mut self, expr: &Expr) {
        if let Expr::MethodCall { receiver, name_span, .. } = expr {
            let receiver = receiver.as_ref();
            if let Some(ty) = self.program.types.borrow().get(receiver) {
                let mut ty = strip_borrows(ty);
                // The `Rc`s and `Arc`s around the value.
                for _ in 0..self.program.seen_through.borrow().get(receiver).copied().unwrap_or(0) {
                    if let Type::Struct(_, args) = ty
                        && let [inner] = args.as_slice()
                    {
                        ty = strip_borrows(inner);
                    }
                }
                self.owners.insert(*name_span, owner_of_type(ty));
            }
        }
        ast::walk_expr(self, expr);
    }
}

struct Finder {
    items: Items,
    receivers: HashMap<Span, String>,
    locals: paco_resolve::Locals,
    /// What `Self` is.
    owner: Option<String>,
    found: Vec<Diagnostic>,
}

impl Finder {
    /// `name` is what the source has at the end of `span`.
    fn report(&mut self, name: &str, span: Span, advice: &Advice) {
        let mut message = format!("`{name}` is deprecated");
        if let Some(text) = &advice.text {
            message += &format!(": {text}");
        } else if let Some(replacement) = &advice.replacement {
            message += &format!(": use `{replacement}`");
        }
        let mut lint = Diagnostic::lint("PACO-L0005", DEPRECATED, span, message);
        if let Some(replacement) = &advice.replacement {
            let written = ast::written_name(name);
            let last = written.rsplit("::").next().unwrap_or(&written);
            if last.len() <= span.end() - span.start() {
                let at = span.with_range(span.end() - last.len(), span.end());
                lint = lint.with_fix(
                    Applicability::Mechanical,
                    format!("use `{replacement}`"),
                    vec![Edit::new(at, replacement.clone())],
                );
            }
        }
        self.found.push(lint);
    }

    /// A path to an item, or to a variant of an enum.
    fn path(&mut self, path: &[String], span: Span) {
        let full = path.join("::");
        if let Some(advice) = self.items.named.get(&full).cloned() {
            self.report(&full, span, &advice);
        } else if let [parent @ .., variant] = path
            && let parent = parent.join("::")
            && let Some(advice) = self.items.named.get(&parent).cloned()
        {
            let variant = ast::written_name(variant).len() + "::".len();
            let end = span.end().saturating_sub(variant).max(span.start());
            self.report(&parent, span.with_range(span.start(), end), &advice);
        }
    }

    fn within(&mut self, owner: String, visit: impl FnOnce(&mut Self)) {
        let outer = self.owner.replace(owner);
        visit(self);
        self.owner = outer;
    }
}

/// Where `path` is written, at the start of `span`.
fn start_of(path: &[String], span: Span) -> Span {
    let written = ast::written_name(&path.join("::")).len();
    span.with_range(span.start(), (span.start() + written).min(span.end()))
}

/// A deprecated item may use others, and the tests of one use it.
fn is_exempt(function: &FnDecl) -> bool {
    function.attrs.iter().any(|attr| matches!(attr.name.as_str(), DEPRECATED | "test" | "bench"))
}

impl MutVisit for Finder {
    fn visit_item_mut(&mut self, item: &mut Item) {
        let owner = members(item).map(|(owner, ..)| owner);
        let is_deprecated = match item {
            Item::Trait(decl) => self.items.named.contains_key(&decl.name),
            Item::Methods(_) | Item::Struct(_) | Item::Enum(_) => {
                owner.as_ref().is_some_and(|owner| self.items.named.contains_key(owner))
            }
            Item::Const(constant) => self.items.named.contains_key(&constant.name),
            Item::Fn(_) | Item::Use(_) | Item::Extern(_) => false,
        };
        match owner {
            _ if is_deprecated => {}
            Some(owner) => self.within(owner, |this| ast::walk_item_mut(this, item)),
            None => ast::walk_item_mut(self, item),
        }
    }

    fn visit_fn_decl_mut(&mut self, function: &mut FnDecl) {
        if !is_exempt(function) {
            ast::walk_fn_decl_mut(self, function);
        }
    }

    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        match expr {
            Expr::Ident(name, span) => {
                let (name, span) = (name.clone(), *span);
                if self.locals.expr(expr).is_none()
                    && let Some(advice) = self.items.named.get(&name).cloned()
                {
                    self.report(&name, span, &advice);
                }
            }
            Expr::MethodCall { method, name_span, .. } => {
                if let Some(owner) = self.receivers.get(name_span)
                    && let Some(advice) = self.items.member(owner.clone(), method).cloned()
                {
                    self.report(method, *name_span, &advice);
                }
            }
            Expr::AssociatedCall { ty, function, name_span, .. } => {
                let of_module = match ty {
                    Ty::Path(path, _) => self.items.named.get(&format!("{}::{function}", path.join("::"))),
                    _ => None,
                };
                let owner = match (owner_of_ty(ty), &self.owner) {
                    (name, Some(owner)) if name == "Self" => owner.clone(),
                    (name, _) => name,
                };
                if let Some(advice) = of_module.or_else(|| self.items.member(owner, function)).cloned() {
                    self.report(function, *name_span, &advice);
                }
            }
            _ => {}
        }
        ast::walk_expr_mut(self, expr);
    }

    fn visit_ty_mut(&mut self, ty: &mut Ty) {
        match ty {
            Ty::Path(path, span) | Ty::Dyn { trait_path: path, span, .. } => {
                let (path, span) = (path.clone(), *span);
                self.path(&path, span);
            }
            Ty::Generic { path, span, .. } => {
                let (path, span) = (path.clone(), start_of(path, *span));
                self.path(&path, span);
            }
            _ => {}
        }
        ast::walk_ty_mut(self, ty);
    }

    fn visit_pat_mut(&mut self, pattern: &mut Pat) {
        if let Pat::Struct { path, span, .. } | Pat::Enum { path, span, .. } = pattern {
            let (path, span) = (path.clone(), start_of(path, *span));
            self.path(&path, span);
        }
        ast::walk_pat_mut(self, pattern);
    }
}
