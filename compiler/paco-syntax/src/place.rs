//! Gives every node of a parsed module its number and counts its positions
//! from the start of its definition, so what a later pass finds out about a
//! function doesn't depend on where in the file the function is (#440).
//!
//! Each match below names every field, so a node added to the tree can't be
//! left out.

use paco_span::{Definition, FileId, NodeId, Span};

use crate::ast::*;

/// Numbers the nodes of `module`, one parsed file, and moves the positions
/// inside its definitions. Returns where each definition starts, for
/// `SourceMap::place`.
pub fn place_module(module: &mut Module) -> Vec<(Definition, usize)> {
    let mut placer = Placer::new(module.span.file_id(), 1);
    placer.moves = true;
    module.items.iter_mut().for_each(|item| placer.item(item));
    placer.starts
}

/// Numbers the definitions the derives of a module made, as if they were at
/// the end of `file`. They are all numbered in one
/// call. Their positions stay as they are: they are those of the template and
/// of what was spliced into it. What compile-time code read from text, as
/// `Code::ident` does, is in no file, and gets the position of its item.
pub fn number_generated(items: &mut [Item], file: FileId) {
    let mut placer = Placer::new(file, Definition::FIRST_GENERATED);
    for item in items {
        placer.template = match item {
            Item::Fn(FnDecl { span, .. })
            | Item::Struct(StructDecl { span, .. })
            | Item::Enum(EnumDecl { span, .. })
            | Item::Trait(TraitDecl { span, .. })
            | Item::Methods(MethodsBlock { span, .. })
            | Item::Const(ConstDecl { span, .. })
            | Item::Extern(ExternBlock { span, .. })
            | Item::Use(UseDecl { span, .. }) => Some(*span),
        };
        placer.item(item);
    }
}

struct Placer {
    file: FileId,
    next_definition: u32,
    /// The definitions around the current node, the outermost first, and the
    /// byte of the file where each starts.
    open: Vec<(Definition, usize)>,
    next_node: u32,
    moves: bool,
    /// The position of the generated item the current node is in.
    template: Option<Span>,
    starts: Vec<(Definition, usize)>,
}

impl Placer {
    fn new(file: FileId, first_definition: u32) -> Self {
        Self {
            file,
            next_definition: first_definition,
            open: Vec::new(),
            next_node: 0,
            moves: false,
            template: None,
            starts: Vec::new(),
        }
    }

    /// Runs `members` for a definition at `span` whose attributes are `attrs`.
    fn define(&mut self, span: &mut Span, attrs: &mut [Attribute], members: impl FnOnce(&mut Self)) {
        let definition = Definition::new(self.file, self.next_definition);
        self.next_definition += 1;
        let start = attrs.iter().map(|attr| attr.span.start()).chain([span.start()]).min().unwrap_or(0);
        self.open.push((definition, start));
        let outer = std::mem::take(&mut self.next_node);
        if self.moves {
            self.starts.push((definition, start));
        }
        self.span(span);
        self.attrs(attrs);
        members(self);
        self.open.pop();
        self.next_node = outer;
    }

    fn span(&mut self, span: &mut Span) {
        let Some(&(definition, _)) = self.open.last() else { return };
        if self.moves {
            // The type that `Self` stands for in a method is written in the
            // definition around the method.
            let written_in = self.open.iter().rev().find(|(_, start)| *start <= span.start());
            if let Some(&(definition, start)) = written_in {
                *span = span.placed_in(definition, start);
            }
        }
        if let Some(template) = self.template.filter(|_| span.anchor().index() == 0) {
            *span = template;
        }
        *span = span.numbered(NodeId { definition, index: self.next_node });
        self.next_node += 1;
    }

    fn item(&mut self, item: &mut Item) {
        match item {
            Item::Fn(function) => self.function(function),
            Item::Struct(StructDecl {
                name: _,
                generics,
                fields,
                methods,
                consts,
                assoc_types,
                is_pub: _,
                is_union: _,
                attrs,
                span,
            }) => self.define(span, attrs, |placer| {
                placer.generics(generics);
                placer.fields(fields);
                placer.members(methods, consts, assoc_types);
            }),
            Item::Enum(EnumDecl {
                name: _,
                generics,
                variants,
                methods,
                consts,
                assoc_types,
                is_pub: _,
                attrs,
                span,
            }) => self.define(span, attrs, |placer| {
                placer.generics(generics);
                for EnumVariant { name: _, fields, discriminant, attrs, span } in variants {
                    placer.span(span);
                    placer.attrs(attrs);
                    match fields {
                        VariantFields::Unit => {}
                        VariantFields::Tuple(types) => types.iter_mut().for_each(|ty| placer.ty(ty)),
                        VariantFields::Struct(fields) => placer.fields(fields),
                    }
                    discriminant.iter_mut().for_each(|value| placer.expr(value));
                }
                placer.members(methods, consts, assoc_types);
            }),
            Item::Trait(TraitDecl { name: _, generics, methods, consts, assoc_types, is_pub: _, attrs, span }) => {
                self.define(span, attrs, |placer| {
                    placer.generics(generics);
                    methods.iter_mut().for_each(|method| placer.signature(method));
                    placer.members(&mut [], consts, assoc_types);
                });
            }
            Item::Methods(MethodsBlock { generics, target, trait_ref, methods, consts, assoc_types, attrs, span }) => {
                self.define(span, attrs, |placer| {
                    placer.generics(generics);
                    placer.ty(target);
                    trait_ref.iter_mut().for_each(|ty| placer.ty(ty));
                    placer.members(methods, consts, assoc_types);
                });
            }
            Item::Const(constant) => self.constant(constant),
            Item::Extern(ExternBlock { abi: _, functions, attrs, span }) => self.define(span, attrs, |placer| {
                functions.iter_mut().for_each(|function| placer.signature(function));
            }),
            // Read as a path of its file, and by tools that rewrite it.
            Item::Use(UseDecl { path: _, alias: _, kind: _, span: _ }) => {}
        }
    }

    fn function(&mut self, function: &mut FnDecl) {
        let FnDecl {
            name: _,
            name_splice,
            generics,
            params,
            return_ty,
            body,
            is_pub: _,
            is_unsafe: _,
            is_iter: _,
            is_comptime: _,
            is_unread: _,
            extern_abi: _,
            attrs,
            span,
        } = function;
        self.define(span, attrs, |placer| {
            name_splice.iter_mut().for_each(|splice| placer.expr(splice));
            placer.generics(generics);
            placer.params(params);
            return_ty.iter_mut().for_each(|ty| placer.ty(ty));
            placer.block(body);
        });
    }

    fn signature(&mut self, function: &mut FnSignature) {
        let FnSignature { name: _, generics, params, return_ty, body, attrs, span } = function;
        self.define(span, attrs, |placer| {
            placer.generics(generics);
            placer.params(params);
            return_ty.iter_mut().for_each(|ty| placer.ty(ty));
            body.iter_mut().for_each(|body| placer.block(body));
        });
    }

    fn constant(&mut self, constant: &mut ConstDecl) {
        let ConstDecl { name: _, ty, value, is_pub: _, attrs, span } = constant;
        self.define(span, attrs, |placer| {
            placer.ty(ty);
            placer.expr(value);
        });
    }

    fn members(&mut self, methods: &mut [FnDecl], consts: &mut [ConstDecl], assoc_types: &mut [AssocTypeDecl]) {
        for AssocTypeDecl { name: _, bounds, default, span } in assoc_types {
            self.span(span);
            bounds.iter_mut().chain(default).for_each(|ty| self.ty(ty));
        }
        consts.iter_mut().for_each(|constant| self.constant(constant));
        methods.iter_mut().for_each(|method| self.function(method));
    }

    fn generics(&mut self, generics: &mut [GenericParam]) {
        for GenericParam { name: _, kind, bounds, span } in generics {
            self.span(span);
            match kind {
                GenericParamKind::Const(ty) | GenericParamKind::ConstPack(ty) => self.ty(ty),
                GenericParamKind::Type
                | GenericParamKind::Lifetime
                | GenericParamKind::Dim
                | GenericParamKind::Projection => {}
            }
            bounds.iter_mut().for_each(|ty| self.ty(ty));
        }
    }

    fn params(&mut self, params: &mut [Param]) {
        for Param { pattern, ty, span } in params {
            self.span(span);
            self.pat(pattern);
            self.ty(ty);
        }
    }

    fn fields(&mut self, fields: &mut [FieldDecl]) {
        for FieldDecl { name: _, ty, is_pub: _, attrs, span } in fields {
            self.span(span);
            self.attrs(attrs);
            self.ty(ty);
        }
    }

    fn attrs(&mut self, attrs: &mut [Attribute]) {
        for Attribute { name: _, args, span } in attrs {
            self.span(span);
            self.attr_args(args);
        }
    }

    fn attr_args(&mut self, args: &mut [AttributeArg]) {
        for arg in args {
            match arg {
                AttributeArg::Literal(_, span)
                | AttributeArg::Path(_, span)
                | AttributeArg::Assign(_, _, span)
                | AttributeArg::AssignLiteral(_, _, span) => self.span(span),
                AttributeArg::Call(_, args, span) => {
                    self.span(span);
                    self.attr_args(args);
                }
                AttributeArg::Nested(attr) => self.attrs(std::slice::from_mut(attr)),
            }
        }
    }

    fn arg_names(&mut self, names: &mut [ArgName]) {
        for ArgName { index: _, name: _, span } in names {
            self.span(span);
        }
    }

    fn block(&mut self, block: &mut Block) {
        let Block { stmts, tail, span } = block;
        self.span(span);
        for statement in stmts {
            match statement {
                Stmt::Let(LetStmt { mutable: _, pattern, ty, value, span }) => {
                    self.span(span);
                    self.pat(pattern);
                    ty.iter_mut().for_each(|ty| self.ty(ty));
                    value.iter_mut().for_each(|value| self.expr(value));
                }
                Stmt::Expr(expr) => self.expr(expr),
                Stmt::Item(item) => self.item(item),
            }
        }
        tail.iter_mut().for_each(|tail| self.expr(tail));
    }

    fn arm(&mut self, arm: &mut MatchArm) {
        let MatchArm { pattern, guard, body, span } = arm;
        self.span(span);
        self.pat(pattern);
        guard.iter_mut().for_each(|guard| self.expr(guard));
        self.expr(body);
    }

    fn select_arm(&mut self, arm: &mut SelectArm) {
        let SelectArm { binding, operation, body, span } = arm;
        self.span(span);
        binding.iter_mut().for_each(|binding| self.pat(binding));
        self.expr(operation);
        self.block(body);
    }

    fn closure_param(&mut self, param: &mut ClosureParam) {
        let ClosureParam { pattern, ty, span } = param;
        self.span(span);
        self.pat(pattern);
        ty.iter_mut().for_each(|ty| self.ty(ty));
    }

    fn quote(&mut self, body: &mut QuoteBody) {
        match body {
            QuoteBody::Item(item) => self.item(item),
            QuoteBody::Expr(expr) | QuoteBody::Field(_, expr) => self.expr(expr),
            QuoteBody::Arm(arm) => self.arm(arm),
        }
    }

    fn exprs(&mut self, exprs: &mut [Expr]) {
        exprs.iter_mut().for_each(|expr| self.expr(expr));
    }

    fn call(&mut self, call: &mut Expr) {
        match call {
            Expr::Call { callee, type_args, args, names, span } => {
                self.span(span);
                self.arg_names(names);
                self.expr(callee);
                type_args.iter_mut().for_each(|ty| self.ty(ty));
                self.exprs(args);
            }
            Expr::MethodCall { receiver, method: _, name_span, type_args, args, names, span } => {
                self.span(span);
                self.span(name_span);
                self.arg_names(names);
                self.expr(receiver);
                type_args.iter_mut().for_each(|ty| self.ty(ty));
                self.exprs(args);
            }
            Expr::AssociatedCall { ty, function: _, name_span, args, names, called: _, span } => {
                self.span(span);
                self.span(name_span);
                self.arg_names(names);
                self.ty(ty);
                self.exprs(args);
            }
            _ => unreachable!("`expr` passes on only calls"),
        }
    }

    fn expr(&mut self, expr: &mut Expr) {
        match expr {
            Expr::Literal(_, span) | Expr::Ident(_, span) | Expr::Continue(span) => self.span(span),
            Expr::Block(block) => self.block(block),
            Expr::Loop { body, span } => {
                self.span(span);
                self.block(body);
            }
            Expr::Unsafe(block, span) => {
                self.span(span);
                self.block(block);
            }
            Expr::If { condition, then_branch, else_branch, span } => {
                self.span(span);
                self.expr(condition);
                self.block(then_branch);
                else_branch.iter_mut().for_each(|branch| self.expr(branch));
            }
            Expr::While { condition, body, span } => {
                self.span(span);
                self.expr(condition);
                self.block(body);
            }
            Expr::Match { scrutinee, arms, span } => {
                self.span(span);
                self.expr(scrutinee);
                arms.iter_mut().for_each(|arm| self.arm(arm));
            }
            Expr::Call { .. } | Expr::MethodCall { .. } | Expr::AssociatedCall { .. } => self.call(expr),
            Expr::Binary { op: _, left, right, span } | Expr::Assign { target: left, value: right, op: _, span } => {
                self.span(span);
                self.expr(left);
                self.expr(right);
            }
            Expr::Index { base, index, span } => {
                self.span(span);
                self.expr(base);
                self.exprs(index);
            }
            Expr::Unary { op: _, expr, span }
            | Expr::Field { base: expr, field: _, span }
            | Expr::Try { expr, span }
            | Expr::Spawn { expr, span }
            | Expr::Comptime { expr, span }
            | Expr::Splice(expr, span)
            | Expr::Yield(expr, span)
            | Expr::Borrow { mutable: _, expr, span } => {
                self.span(span);
                self.expr(expr);
            }
            Expr::Cast { expr, ty, span } => {
                self.span(span);
                self.expr(expr);
                self.ty(ty);
            }
            Expr::Return(value, span) | Expr::Break(value, span) => {
                self.span(span);
                value.iter_mut().for_each(|value| self.expr(value));
            }
            Expr::Closure { is_move: _, params, body, span } => {
                self.span(span);
                params.iter_mut().for_each(|param| self.closure_param(param));
                self.expr(body);
            }
            Expr::Select { arms, default, span } => {
                self.span(span);
                arms.iter_mut().for_each(|arm| self.select_arm(arm));
                default.iter_mut().for_each(|block| self.block(block));
            }
            Expr::Quote(body, span) => {
                self.span(span);
                self.quote(body);
            }
            Expr::StructLiteral { ty, fields, span } => {
                self.span(span);
                self.ty(ty);
                fields.iter_mut().for_each(|(_, value)| self.expr(value));
            }
            Expr::Tuple(items, span) | Expr::Array(items, span) => {
                self.span(span);
                self.exprs(items);
            }
            Expr::ArrayRepeat { value, len, span } => {
                self.span(span);
                self.expr(value);
                self.ty(len);
            }
        }
    }

    fn pat(&mut self, pattern: &mut Pat) {
        match pattern {
            Pat::Ident(_, span) | Pat::Wildcard(span) | Pat::Literal(_, span) => self.span(span),
            Pat::Tuple(items, span) | Pat::Enum { path: _, fields: items, span } | Pat::Or(items, span) => {
                self.span(span);
                items.iter_mut().for_each(|item| self.pat(item));
            }
            Pat::Struct { path: _, fields, rest: _, span } => {
                self.span(span);
                fields.iter_mut().for_each(|(_, pattern)| self.pat(pattern));
            }
            Pat::Range { start, end, inclusive: _, span } => {
                self.span(span);
                self.pat(start);
                self.pat(end);
            }
            Pat::Binding { name: _, pattern, span } | Pat::Reference { mutable: _, pattern, span } => {
                self.span(span);
                self.pat(pattern);
            }
            Pat::Splice(expr, span) => {
                self.span(span);
                self.expr(expr);
            }
        }
    }

    fn ty(&mut self, ty: &mut Ty) {
        match ty {
            Ty::Path(_, span)
            | Ty::Infer(span)
            | Ty::Never(span)
            | Ty::DynDim(span)
            | Ty::Expand(_, span)
            | Ty::Existential(_, span) => self.span(span),
            Ty::Generic { path: _, args, span }
            | Ty::Dyn { trait_path: _, args, span }
            | Ty::Tuple(args, span)
            | Ty::Array(args, span) => {
                self.span(span);
                args.iter_mut().for_each(|arg| self.ty(arg));
            }
            Ty::Slice(ty, span)
            | Ty::Borrow { mutable: _, lifetime: _, ty, span }
            | Ty::RawPointer { mutable: _, ty, span }
            | Ty::AssocBinding(_, ty, span) => {
                self.span(span);
                self.ty(ty);
            }
            Ty::Fn { params, return_ty, extern_abi: _, is_unsafe: _, is_move: _, span } => {
                self.span(span);
                params.iter_mut().for_each(|param| self.ty(param));
                return_ty.iter_mut().for_each(|ty| self.ty(ty));
            }
            Ty::Const(expr, span) | Ty::Splice(expr, span) => {
                self.span(span);
                self.expr(expr);
            }
        }
    }
}
