//! The lints of spec §13 "Lints", and `#[allow(name)]`, which silences them.

use std::collections::HashSet;

use paco_diag::{Applicability, Diagnostic, Edit, Reporter};
use paco_span::{Definition, Span};
use paco_syntax::ast::{
    self, Attribute, AttributeArg, BinaryOp, Block, ConstDecl, Expr, FnDecl, Item, Literal, Module, Pat, Stmt, Ty,
    UnaryOp, Visit,
};
use paco_syntax::parse::expr_span;

use crate::deprecated::{self, DEPRECATED};
use crate::{FloatWidth, Program, Type, float_intrinsic_arity, satisfies, strip_borrows};

pub(crate) const BLOCKING_CALL_ON_WORKER: &str = "blocking_call_on_worker";
pub(crate) const OPAQUE_STRUCT_POINTER: &str = "opaque_struct_pointer";
const UNHANDLED_RESULT: &str = "unhandled_result";
const NEEDLESS_MOVE_SELF: &str = "needless_move_self";
const STRING_BYTE_BOUNDARY: &str = "string_byte_boundary";
const NEEDLESS_UNSAFE: &str = "needless_unsafe";
const UNUSED_ALLOW: &str = "unused_allow";
const EMULATED_FLOAT: &str = "emulated_float";

/// Every name `#[allow(..)]` takes.
const NAMES: [&str; 9] = [
    DEPRECATED,
    BLOCKING_CALL_ON_WORKER,
    OPAQUE_STRUCT_POINTER,
    UNHANDLED_RESULT,
    NEEDLESS_MOVE_SELF,
    STRING_BYTE_BOUNDARY,
    NEEDLESS_UNSAFE,
    UNUSED_ALLOW,
    EMULATED_FLOAT,
];

/// Runs the lints on a module that has no error, and drops from `reporter`
/// those that an `#[allow]` in it covers.
pub(crate) fn check(module: &Module, imports: &[(String, &Module)], program: &Program, reporter: &mut Reporter) {
    let mut allows = Allows::default();
    allows.visit_module(module);
    allows.unknown.drain(..).for_each(|diagnostic| reporter.push(diagnostic));
    check_private_types(module, reporter);
    deprecated::check_attributes(module, reporter);
    let clean = !reporter.has_errors();
    if clean {
        let mut lints = Lints { module, program, found: Vec::new(), emulated: Vec::new() };
        lints.visit_module(module);
        let Lints { mut found, emulated, .. } = lints;
        // Every operation counts for an `#[allow]`; the first one left is reported.
        for (ty, span) in emulated {
            let allowed = allows.cover(EMULATED_FLOAT, span);
            let first = !found.iter().chain(reporter.diagnostics()).any(|lint: &Diagnostic| {
                lint.lint_name() == Some(EMULATED_FLOAT) && lint.primary().message.starts_with(&format!("`{ty}`"))
            });
            if !allowed && first {
                found.push(emulated_float(&ty, span));
            }
        }
        found.extend(deprecated::uses(module, imports, program));
        found.into_iter().for_each(|lint| reporter.push(lint));
    }
    reporter.retain(|diagnostic| match diagnostic.lint_name() {
        Some(name) => !allows.cover(name, diagnostic.primary().span),
        None => true,
    });
    if clean {
        for allow in allows.found.iter().filter(|allow| !allow.used && allow.name != UNUSED_ALLOW) {
            if allows.found.iter().any(|other| other.name == UNUSED_ALLOW && other.covers(allow.item)) {
                continue;
            }
            let message = format!("`#[allow({})]` silences nothing here", allow.name);
            reporter.push(Diagnostic::lint("PACO-L0011", UNUSED_ALLOW, allow.span, message));
        }
    }
}

fn emulated_float(ty: &str, span: Span) -> Diagnostic {
    let message = format!("`{ty}` arithmetic is emulated on this target, so it is slower than `f32`");
    Diagnostic::lint("PACO-L0012", EMULATED_FLOAT, span, message)
        .with_note(format!("keep the data in `{ty}` and compute in `f32`; this is reported once for each type"))
}

/// One name of an `#[allow]`, and the item it is on.
struct Allow {
    name: String,
    span: Span,
    item: Span,
    /// The definitions written inside `item`, whose positions are counted
    /// from their own start.
    members: HashSet<Definition>,
    used: bool,
}

impl Allow {
    fn covers(&self, span: Span) -> bool {
        contains(self.item, span) || self.members.contains(&span.anchor())
    }
}

/// Whether `inner` is part of `outer`, both of one definition.
fn contains(outer: Span, inner: Span) -> bool {
    outer.anchor() == inner.anchor() && outer.start() <= inner.start() && inner.end() <= outer.end()
}

#[derive(Default)]
struct Allows {
    found: Vec<Allow>,
    /// The definitions seen so far, an item before its members.
    definitions: Vec<Definition>,
    unknown: Vec<Diagnostic>,
}

impl Allows {
    /// Whether an `#[allow(name)]` covers `span`; every one that does is used.
    fn cover(&mut self, name: &str, span: Span) -> bool {
        let mut covered = false;
        for allow in self.found.iter_mut().filter(|allow| allow.name == name && allow.covers(span)) {
            allow.used = true;
            covered = true;
        }
        covered
    }

    fn collect(&mut self, attrs: &[Attribute], item: Span) {
        for attr in attrs.iter().filter(|attr| attr.name == "allow") {
            if attr.args.is_empty() {
                self.reject(attr.span, "`#[allow]` needs the name of a lint".to_string());
            }
            for arg in &attr.args {
                match arg {
                    AttributeArg::Path(path, span) => match path.as_slice() {
                        [name] if NAMES.contains(&name.as_str()) => {
                            self.found.push(Allow {
                                name: name.clone(),
                                span: *span,
                                item,
                                members: HashSet::new(),
                                used: false,
                            });
                        }
                        _ => self.reject(*span, format!("no lint is named `{}`", path.join("::"))),
                    },
                    AttributeArg::Literal(_, span)
                    | AttributeArg::Assign(_, _, span)
                    | AttributeArg::Call(_, _, span)
                    | AttributeArg::AssignLiteral(_, _, span) => {
                        self.reject(
                            *span,
                            "`#[allow]` takes the name of a lint, as in `#[allow(unhandled_result)]`".into(),
                        );
                    }
                    AttributeArg::Nested(nested) => {
                        self.reject(nested.span, "`#[allow]` takes the names of lints".to_string());
                    }
                }
            }
        }
    }

    /// Collects the `#[allow]`s of the definition at `item` and visits what is
    /// inside it with `members`.
    fn within(&mut self, attrs: &[Attribute], item: Span, members: impl FnOnce(&mut Self)) {
        self.definitions.push(item.anchor());
        let (own, first) = (self.found.len(), self.definitions.len());
        self.collect(attrs, item);
        let inner = self.found.len();
        members(self);
        for allow in &mut self.found[own..inner] {
            allow.members.extend(&self.definitions[first..]);
        }
    }

    fn constants(&mut self, constants: &[ConstDecl]) {
        self.definitions.extend(constants.iter().map(|constant| constant.span.anchor()));
    }

    fn reject(&mut self, span: Span, message: String) {
        let note = format!("the lints are {}", NAMES.map(|name| format!("`{name}`")).join(", "));
        self.unknown.push(Diagnostic::error("PACO-E0378", span, message).with_note(note));
    }

    fn misplaced(&mut self, attrs: &[Attribute]) {
        for attr in attrs.iter().filter(|attr| attr.name == "allow") {
            self.reject(attr.span, "`#[allow]` goes on a function, a method, a type, a trait or a block".to_string());
        }
    }
}

impl Visit for Allows {
    fn visit_item(&mut self, item: &Item) {
        match item {
            // A function's own attributes are `visit_fn_decl`'s.
            Item::Fn(_) | Item::Use(_) => ast::walk_item(self, item),
            Item::Const(decl) => self.within(&[], decl.span, |this| ast::walk_item(this, item)),
            Item::Struct(decl) => self.within(&decl.attrs, decl.span, |this| {
                decl.fields.iter().for_each(|field| this.misplaced(&field.attrs));
                this.constants(&decl.consts);
                ast::walk_item(this, item);
            }),
            Item::Enum(decl) => self.within(&decl.attrs, decl.span, |this| {
                decl.variants.iter().for_each(|variant| this.misplaced(&variant.attrs));
                this.constants(&decl.consts);
                ast::walk_item(this, item);
            }),
            Item::Trait(decl) => self.within(&decl.attrs, decl.span, |this| {
                this.constants(&decl.consts);
                for method in &decl.methods {
                    // A method with a default body is also in the block made of them.
                    let attrs = if method.body.is_none() { method.attrs.as_slice() } else { &[] };
                    this.within(attrs, method.span, |_| {});
                }
            }),
            Item::Methods(block) => self.within(&block.attrs, block.span, |this| {
                this.constants(&block.consts);
                ast::walk_item(this, item);
            }),
            Item::Extern(block) => self.within(&block.attrs, block.span, |this| {
                block.functions.iter().for_each(|function| this.within(&function.attrs, function.span, |_| {}));
            }),
        }
    }

    fn visit_fn_decl(&mut self, function: &FnDecl) {
        self.within(&function.attrs, function.span, |this| ast::walk_fn_decl(this, function));
    }
}

/// `PACO-E0377`: a `pub` function, method or field whose type names a type of
/// the module that is not `pub`, so no other module could write it.
fn check_private_types(module: &Module, reporter: &mut Reporter) {
    let declared = |public: bool| -> HashSet<&str> {
        module
            .items
            .iter()
            .filter_map(|item| match item {
                Item::Struct(decl) if decl.is_pub == public => Some(decl.name.as_str()),
                Item::Enum(decl) if decl.is_pub == public => Some(decl.name.as_str()),
                _ => None,
            })
            .collect()
    };
    let private = declared(false);
    if private.is_empty() {
        return;
    }
    let mut check = |item: &str, ty: &Ty| {
        let mut found = Vec::new();
        named_types(ty, &mut found);
        if let Some((name, span)) = found.into_iter().find(|(name, _)| private.contains(name.as_str())) {
            let message = format!("public `{item}` mentions the private type `{name}`");
            reporter.push(
                Diagnostic::error("PACO-E0377", span, message)
                    .with_note(format!("make `{name}` `pub`, or `{item}` private")),
            );
        }
    };
    let mut signature = |owner: Option<&str>, function: &FnDecl| {
        // An `extern "C"` function is `pub` for C, which has no use for a name.
        if !function.is_pub || function.extern_abi.is_some() {
            return;
        }
        let name = ast::base_method_name(&function.name);
        let name = owner.map_or_else(|| name.to_string(), |owner| format!("{owner}::{name}"));
        // `self` has the type the method belongs to.
        let params =
            function.params.iter().filter(|param| !matches!(&param.pattern, Pat::Ident(name, _) if name == "self"));
        params.map(|param| &param.ty).chain(&function.return_ty).for_each(|ty| check(&name, ty));
    };
    for item in &module.items {
        match item {
            Item::Fn(function) => signature(None, function),
            Item::Struct(decl) if decl.is_pub => {
                decl.methods.iter().for_each(|method| signature(Some(&decl.name), method));
            }
            Item::Enum(decl) if decl.is_pub => {
                decl.methods.iter().for_each(|method| signature(Some(&decl.name), method));
            }
            Item::Methods(block) if block.trait_ref.is_none() => {
                let mut target = Vec::new();
                named_types(&block.target, &mut target);
                if !target.iter().any(|(name, _)| private.contains(name.as_str())) {
                    let owner = paco_syntax::fmt::format_ty(&block.target);
                    block.methods.iter().for_each(|method| signature(Some(&owner), method));
                }
            }
            _ => {}
        }
    }
    for item in &module.items {
        if let Item::Struct(decl) = item
            && decl.is_pub
        {
            for field in decl.fields.iter().filter(|field| field.is_pub) {
                check(&format!("{}.{}", decl.name, field.name), &field.ty);
            }
        }
    }
}

/// The names of one segment that `ty` mentions, each where it is written.
fn named_types(ty: &Ty, found: &mut Vec<(String, Span)>) {
    let mut name = |path: &[String], span: Span| {
        if let [name] = path {
            found.push((name.clone(), span));
        }
    };
    match ty {
        Ty::Path(path, span) => name(path, *span),
        Ty::Generic { path, args, span } => {
            name(path, *span);
            args.iter().for_each(|arg| named_types(arg, found));
        }
        Ty::Tuple(items, _) => items.iter().for_each(|item| named_types(item, found)),
        Ty::Slice(ty, _) | Ty::Borrow { ty, .. } | Ty::RawPointer { ty, .. } | Ty::AssocBinding(_, ty, _) => {
            named_types(ty, found);
        }
        Ty::Array(args, _) => named_types(&args[0], found),
        Ty::Fn { params, return_ty, .. } => {
            params.iter().chain(return_ty.as_deref()).for_each(|ty| named_types(ty, found));
        }
        Ty::Dyn { .. }
        | Ty::Infer(_)
        | Ty::Never(_)
        | Ty::Const(..)
        | Ty::DynDim(_)
        | Ty::Expand(..)
        | Ty::Existential(..)
        | Ty::Splice(..) => {}
    }
}

struct Lints<'a> {
    module: &'a Module,
    program: &'a Program,
    found: Vec<Diagnostic>,
    /// The type and place of every operation on an emulated float.
    emulated: Vec<(String, Span)>,
}

impl Lints<'_> {
    fn type_of(&self, expr: &Expr) -> Option<Type> {
        self.program.types.borrow().get(expr).cloned()
    }

    fn is_result(&self, expr: &Expr) -> bool {
        matches!(self.type_of(expr), Some(Type::Enum(name, _)) if name == "Result")
    }

    /// Reports each `Result` that `expr`, whose value nobody takes, can give.
    fn discarded(&mut self, expr: &Expr, is_statement: bool) {
        match expr {
            Expr::Block(block) | Expr::Unsafe(block, _) => self.discarded_tail(block),
            Expr::If { then_branch, else_branch, .. } => {
                self.discarded_tail(then_branch);
                if let Some(other) = else_branch {
                    self.discarded(other, false);
                }
            }
            Expr::Match { arms, .. } => arms.iter().for_each(|arm| self.discarded(&arm.body, false)),
            Expr::Try { .. } => {}
            _ if self.is_result(expr) => {
                let span = expr_span(expr);
                let message = "this `Result` is discarded, so an error in it is lost";
                let mut lint = Diagnostic::lint("PACO-L0007", UNHANDLED_RESULT, span, message)
                    .with_note("handle it with `?` or `match`, or write `let _ = ..` to discard it on purpose");
                if is_statement {
                    let start = span.with_range(span.start(), span.start());
                    lint = lint.with_fix(
                        Applicability::Review,
                        "discard it on purpose",
                        vec![Edit::new(start, "let _ = ")],
                    );
                }
                self.found.push(lint);
            }
            _ => {}
        }
    }

    fn discarded_tail(&mut self, block: &Block) {
        if let Some(tail) = &block.tail {
            self.discarded(tail, false);
        }
    }

    /// The bytes of a string literal, or of a constant that is one.
    fn known_string<'e>(&'e self, expr: &'e Expr) -> Option<&'e str> {
        match expr {
            Expr::Literal(Literal::String(text), _) => Some(text),
            Expr::Ident(name, _) if self.program.locals.expr(expr).is_none() => match self.constant(name)? {
                Expr::Literal(Literal::String(text), _) => Some(text),
                _ => None,
            },
            Expr::Borrow { expr, .. } => self.known_string(expr),
            _ => None,
        }
    }

    fn known_int(&self, expr: &Expr) -> Option<i128> {
        match expr {
            Expr::Literal(Literal::Int(value), _) => value.to_string().parse().ok(),
            Expr::Unary { op: UnaryOp::Neg, expr, .. } => Some(-self.known_int(expr)?),
            Expr::Ident(name, _) if self.program.locals.expr(expr).is_none() => match self.constant(name)? {
                Expr::Ident(..) => None,
                value => self.known_int(value),
            },
            _ => None,
        }
    }

    fn constant(&self, name: &str) -> Option<&Expr> {
        self.module.items.iter().find_map(|item| match item {
            Item::Const(decl) if decl.name == name => Some(&decl.value),
            _ => None,
        })
    }

    /// `PACO-L0009`: `"héllo".get(0..2)`.
    fn check_byte_range(&mut self, receiver: &Expr, start: &Expr, end: &Expr, span: Span) {
        let Some(text) = self.known_string(receiver) else { return };
        let (Some(start), Some(end)) = (self.known_int(start), self.known_int(end)) else { return };
        let why = [start, end].into_iter().find_map(|bound| match usize::try_from(bound) {
            Ok(at) if at > text.len() => Some(format!("byte {bound} is past the end of the string, at {}", text.len())),
            Ok(at) if !text.is_char_boundary(at) => Some(format!("byte {bound} is inside a character")),
            Ok(_) => None,
            Err(_) => Some(format!("byte {bound} is before the start of the string")),
        });
        if let Some(why) = why {
            let message = "this range is always `None`";
            self.found.push(Diagnostic::lint("PACO-L0009", STRING_BYTE_BOUNDARY, span, message).with_note(why));
        }
    }

    fn check_emulated(&mut self, operand: &Expr, span: Span) {
        if let Some(ty @ Type::Float(FloatWidth::F16 | FloatWidth::BF16)) =
            self.type_of(operand).as_ref().map(strip_borrows)
        {
            self.emulated.push((ty.name(), span));
        }
    }

    /// `PACO-L0008`: a method that takes `self` and only reads it.
    fn check_self(&mut self, owner: &str, method: &FnDecl) {
        let name = ast::base_method_name(&method.name);
        let Some(param) = method.params.first() else { return };
        let Pat::Ident(this, span) = &param.pattern else { return };
        if this != "self" || !matches!(&param.ty, Ty::Path(..) | Ty::Generic { .. }) {
            return;
        }
        let declared_by_trait = self.program.traits.values().any(|info| {
            info.method_sigs.get(name).is_some_and(|sig| sig.receiver.as_ref().is_some_and(|this| this.by_value))
        });
        // An adapter ends the iterator it takes.
        let is_iterator = self.program.methods.contains_key(&(owner.to_string(), "next".to_string()));
        if declared_by_trait
            || is_iterator
            || name == "drop"
            || name.starts_with("into_")
            || self.releases(owner)
            || self.has_assoc_types(owner)
        {
            return;
        }
        let ty = Type::Struct(owner.to_string(), Vec::new());
        if satisfies(&ty, "Copy", self.program, None) || self.program.copy_types.contains(owner) {
            return;
        }
        let mut uses = SelfUses { program: self.program, moved: false };
        uses.visit_block(&method.body);
        if !uses.moved {
            let message = format!("`{name}` takes `self` and only reads it");
            self.found.push(
                Diagnostic::lint("PACO-L0008", NEEDLESS_MOVE_SELF, *span, message)
                    .with_note("take `&self`, so that the caller keeps the value")
                    .with_fix(Applicability::Review, "borrow it", vec![Edit::new(*span, "&self")]),
            );
        }
    }

    /// Whether `owner` declares associated types: it is written for a trait,
    /// such as `Pullback`, that this module may not import.
    fn has_assoc_types(&self, owner: &str) -> bool {
        self.module.items.iter().any(|item| match item {
            Item::Struct(decl) => decl.name == owner && !decl.assoc_types.is_empty(),
            Item::Enum(decl) => decl.name == owner && !decl.assoc_types.is_empty(),
            Item::Methods(block) => {
                !block.assoc_types.is_empty()
                    && matches!(&block.target, Ty::Path(path, _) | Ty::Generic { path, .. } if path.last().is_some_and(|name| name == owner))
            }
            _ => false,
        })
    }

    /// Whether dropping an `owner` runs a `drop` of its own or of a field, so
    /// that a method which takes `self` may be there to end it.
    fn releases(&self, owner: &str) -> bool {
        if self.program.has_drop(owner) {
            return true;
        }
        self.module.items.iter().any(|item| match item {
            Item::Struct(decl) if decl.name == owner => decl.fields.iter().any(|field| {
                let mut names = Vec::new();
                named_types(&field.ty, &mut names);
                names.iter().any(|(name, _)| name != owner && self.program.has_drop(name))
            }),
            _ => false,
        })
    }
}

impl Visit for Lints<'_> {
    fn visit_item(&mut self, item: &Item) {
        match item {
            Item::Struct(decl) => decl.methods.iter().for_each(|method| self.check_self(&decl.name, method)),
            Item::Enum(decl) => decl.methods.iter().for_each(|method| self.check_self(&decl.name, method)),
            Item::Methods(block) => {
                if let Ty::Path(path, _) | Ty::Generic { path, .. } = &block.target
                    && let [owner] = path.as_slice()
                {
                    block.methods.iter().for_each(|method| self.check_self(owner, method));
                }
            }
            _ => {}
        }
        ast::walk_item(self, item);
    }

    fn visit_block(&mut self, block: &Block) {
        for statement in &block.stmts {
            if let Stmt::Expr(expr) = statement {
                self.discarded(expr, true);
            }
        }
        ast::walk_block(self, block);
    }

    fn visit_expr(&mut self, expr: &Expr) {
        match expr {
            Expr::Loop { body, .. } | Expr::While { body, .. } => self.discarded_tail(body),
            Expr::Unsafe(_, span) if !self.program.unsafe_operations.borrow().iter().any(|at| contains(*span, *at)) => {
                let message = "nothing in this block needs `unsafe`";
                let keyword = span.with_range(span.start(), span.start() + "unsafe ".len());
                self.found.push(Diagnostic::lint("PACO-L0010", NEEDLESS_UNSAFE, *span, message).with_fix(
                    Applicability::Mechanical,
                    "remove `unsafe`",
                    vec![Edit::new(keyword, "")],
                ));
            }
            Expr::MethodCall { receiver, method, args, span, .. } => {
                if let ("get", [Expr::AssociatedCall { ty: Ty::Path(path, _), args: bounds, .. }]) =
                    (method.as_str(), args.as_slice())
                    && path.len() == 1
                    && path[0] == ast::RANGE_TYPE
                    && let [start, end] = bounds.as_slice()
                {
                    self.check_byte_range(receiver, start, end, *span);
                }
                if float_intrinsic_arity(method).is_some() {
                    self.check_emulated(receiver, *span);
                }
            }
            Expr::Binary {
                op: BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Rem,
                left,
                span,
                ..
            } => {
                self.check_emulated(left, *span);
            }
            Expr::Assign { target, op: Some(_), span, .. } => self.check_emulated(target, *span),
            Expr::Unary { op: UnaryOp::Neg, expr: operand, span } if !matches!(operand.as_ref(), Expr::Literal(..)) => {
                self.check_emulated(operand, *span);
            }
            _ => {}
        }
        ast::walk_expr(self, expr);
    }
}

/// Finds whether a body does anything with `self` that `&self` would not
/// allow. What it can't tell counts as a move.
struct SelfUses<'a> {
    program: &'a Program,
    moved: bool,
}

/// `expr` as a path of fields that starts at `self`.
fn is_self_place(expr: &Expr) -> bool {
    match expr {
        Expr::Ident(name, _) => name == "self",
        Expr::Field { base, .. } => is_self_place(base),
        _ => false,
    }
}

struct MentionsSelf(bool);

impl Visit for MentionsSelf {
    fn visit_expr(&mut self, expr: &Expr) {
        self.0 |= matches!(expr, Expr::Ident(name, _) if name == "self");
        ast::walk_expr(self, expr);
    }
}

impl SelfUses<'_> {
    /// A use of `self` or one of its fields by value.
    fn value(&mut self, place: &Expr) {
        let ty = self.program.types.borrow().get(place).cloned();
        // Without the bounds in scope, a type parameter may be one that moves.
        self.moved |= !ty.is_some_and(|ty| !holds_generic(&ty) && satisfies(&ty, "Copy", self.program, None));
    }
}

impl Visit for SelfUses<'_> {
    fn visit_expr(&mut self, expr: &Expr) {
        if is_self_place(expr) {
            return self.value(expr);
        }
        match expr {
            Expr::Borrow { mutable, expr, .. } if is_self_place(expr) => self.moved |= mutable,
            Expr::MethodCall { receiver, args, .. } if is_self_place(receiver) => {
                let by = self.program.receivers.borrow().get(receiver.as_ref()).copied();
                match by {
                    Some(mutable) => self.moved |= mutable,
                    None => self.value(receiver),
                }
                args.iter().for_each(|arg| self.visit_expr(arg));
            }
            Expr::Index { base, index, .. } if is_self_place(base) => {
                self.value(expr);
                index.iter().for_each(|index| self.visit_expr(index));
            }
            Expr::Binary {
                op: BinaryOp::Eq | BinaryOp::Ne | BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge,
                left,
                right,
                ..
            } => {
                for side in [left, right].into_iter().filter(|side| !is_self_place(side)) {
                    self.visit_expr(side);
                }
            }
            Expr::Match { scrutinee, arms, .. } if is_self_place(scrutinee) => {
                let borrowed = self.program.borrowed_matches.borrow().get(scrutinee.as_ref()).copied();
                match borrowed {
                    Some(mutable) => self.moved |= mutable,
                    None => self.value(scrutinee),
                }
                for arm in arms {
                    arm.guard.iter().chain([&arm.body]).for_each(|expr| self.visit_expr(expr));
                }
            }
            Expr::Assign { target, .. } if mentions_self(target) => self.moved = true,
            Expr::Closure { .. } | Expr::Spawn { .. } => self.moved |= mentions_self(expr),
            _ => ast::walk_expr(self, expr),
        }
    }
}

fn mentions_self(expr: &Expr) -> bool {
    let mut finder = MentionsSelf(false);
    finder.visit_expr(expr);
    finder.0
}

/// Whether a value of `ty` holds one of a type parameter's type.
fn holds_generic(ty: &Type) -> bool {
    match ty {
        Type::Generic(_) => true,
        Type::Struct(_, items) | Type::Enum(_, items) | Type::Tuple(items) => items.iter().any(holds_generic),
        _ => false,
    }
}
