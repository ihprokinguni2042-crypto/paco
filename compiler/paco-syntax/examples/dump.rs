//! `dump tokens <file>` and `dump ast <file>`: the text that `selfhost/`, the
//! front end written in Paco, must print for the same file. The differential
//! test of `paco-driver` includes this file as a module.

use std::{fmt::Write as _, process::ExitCode};

use paco_diag::Reporter;
use paco_span::{SourceMap, Span};
use paco_syntax::{
    ast::{
        ArgName, AssocTypeDecl, Attribute, AttributeArg, Block, ConstDecl, EnumDecl, EnumVariant, Expr, ExternBlock,
        FieldDecl, FnDecl, FnSignature, GenericParam, GenericParamKind, Item, Literal, MatchArm, MethodsBlock, Module,
        Param, Pat, QuoteBody, SelectArm, Stmt, StructDecl, TraitDecl, Ty, UseDecl, UsePathKind, VariantFields,
    },
    lex::{Token, lex},
    parse::parse_unplaced,
};

#[allow(dead_code, reason = "the differential test includes this file as a module and calls `run`")]
fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [command, path] = args.as_slice() else {
        eprintln!("usage: dump tokens|ast <file>");
        return ExitCode::from(2);
    };
    let source = match std::fs::read_to_string(path) {
        Ok(source) => source,
        Err(error) => {
            eprintln!("{path}: {error}");
            return ExitCode::from(2);
        }
    };
    match run(command, path, &source) {
        Ok(text) => {
            print!("{text}");
            ExitCode::SUCCESS
        }
        Err(diagnostics) => {
            eprint!("{diagnostics}");
            ExitCode::FAILURE
        }
    }
}

/// The dump of `source`, or its diagnostics when it has errors.
pub fn run(command: &str, path: &str, source: &str) -> Result<String, String> {
    let mut sources = SourceMap::new();
    let file = sources.add_file(path, source);
    let mut reporter = Reporter::new();
    let tokens = lex(source, file, &mut reporter);
    let text = match command {
        "tokens" => dump_tokens(&tokens),
        _ => parse_unplaced(&tokens, &mut reporter).map(|module| dump_ast(&module)).unwrap_or_default(),
    };
    if reporter.has_errors() { Err(reporter.emit_to_string(&sources)) } else { Ok(text) }
}

/// One token per line: `<kind> <start>..<end> <text>`.
pub fn dump_tokens(tokens: &[Token]) -> String {
    let mut out = String::new();
    for token in tokens {
        let _ = write!(out, "{:?} {}..{} ", token.kind, token.span.start(), token.span.end());
        quote(&mut out, &token.lexeme, '"');
        out.push('\n');
    }
    out
}

/// One node per line, `<field>: (<Kind> <start>..<end> <attributes>`, with its
/// children below it, two spaces deeper, in declaration order of the fields.
/// `<field>` names the parent's field the node is in. `Item::Fn(decl)`,
/// `Stmt::Expr(expr)` and `Expr::Block(block)` add nothing to the node they
/// hold and print as it.
pub fn dump_ast(module: &Module) -> String {
    let mut dump = Dump { out: String::new(), depth: 0 };
    dump.module(module);
    dump.out.push('\n');
    dump.out
}

/// `value` as Paco prints a float: with an exponent from 1e21 up and below 1e-6.
fn float(value: f64) -> String {
    if value == 0.0 || (1e-6..1e21).contains(&value) { value.to_string() } else { format!("{value:e}") }
}

/// `text` as a Paco literal between two `delimiter`s.
fn quote(out: &mut String, text: &str, delimiter: char) {
    out.push(delimiter);
    for ch in text.chars() {
        match ch {
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            '\0' => out.push_str("\\0"),
            '\\' => out.push_str("\\\\"),
            _ if ch == delimiter => {
                out.push('\\');
                out.push(ch);
            }
            _ if (ch as u32) < 32 || ch as u32 == 127 => {
                let _ = write!(out, "\\u{{{:x}}}", ch as u32);
            }
            _ => out.push(ch),
        }
    }
    out.push(delimiter);
}

struct Dump {
    out: String,
    depth: usize,
}

impl Dump {
    fn open(&mut self, field: &str, kind: &str, span: Span) {
        if self.depth > 0 {
            self.out.push('\n');
        }
        for _ in 0..self.depth {
            self.out.push_str("  ");
        }
        if !field.is_empty() {
            self.out.push_str(field);
            self.out.push_str(": ");
        }
        let _ = write!(self.out, "({kind} {}..{}", span.start(), span.end());
        self.depth += 1;
    }

    fn close(&mut self) {
        self.out.push(')');
        self.depth -= 1;
    }

    fn flag(&mut self, name: &str, set: bool) {
        if set {
            self.out.push(' ');
            self.out.push_str(name);
        }
    }

    fn word(&mut self, name: &str, value: &str) {
        self.out.push(' ');
        self.out.push_str(name);
        self.out.push('=');
        self.out.push_str(value);
    }

    fn place(&mut self, name: &str, span: Span) {
        self.word(name, &format!("{}..{}", span.start(), span.end()));
    }

    fn text(&mut self, name: &str, value: &str) {
        self.word(name, "");
        quote(&mut self.out, value, '"');
    }

    fn path(&mut self, name: &str, path: &[String]) {
        self.text(name, &path.join("::"));
    }

    fn literal(&mut self, literal: &Literal) {
        match literal {
            Literal::Int(value) => self.word("int", &value.to_string()),
            Literal::Float(value) => self.word("float", &float(*value)),
            Literal::Bool(value) => self.word("bool", if *value { "true" } else { "false" }),
            Literal::String(value) => self.text("string", value),
            Literal::Char(value) => {
                self.word("char", "");
                quote(&mut self.out, &value.to_string(), '\'');
            }
        }
    }

    fn module(&mut self, module: &Module) {
        self.open("", "Module", module.span);
        if let Some(name) = &module.name {
            self.open("name", "ModuleDecl", name.span);
            self.text("name", &name.name);
            self.close();
        }
        for item in &module.items {
            self.item("items", item);
        }
        self.close();
    }

    fn item(&mut self, field: &str, item: &Item) {
        match item {
            Item::Fn(decl) => self.fn_decl(field, decl),
            Item::Struct(decl) => self.struct_decl(field, decl),
            Item::Enum(decl) => self.enum_decl(field, decl),
            Item::Trait(decl) => self.trait_decl(field, decl),
            Item::Methods(block) => self.methods_block(field, block),
            Item::Use(decl) => self.use_decl(field, decl),
            Item::Const(decl) => self.const_decl(field, decl),
            Item::Extern(block) => self.extern_block(field, block),
        }
    }

    fn attribute(&mut self, field: &str, attribute: &Attribute) {
        self.open(field, "Attribute", attribute.span);
        self.text("name", &attribute.name);
        for arg in &attribute.args {
            self.attribute_arg("args", arg);
        }
        self.close();
    }

    fn attribute_arg(&mut self, field: &str, arg: &AttributeArg) {
        match arg {
            AttributeArg::Literal(literal, span) => {
                self.open(field, "AttributeArg::Literal", *span);
                self.literal(literal);
            }
            AttributeArg::Path(path, span) => {
                self.open(field, "AttributeArg::Path", *span);
                self.path("path", path);
            }
            AttributeArg::Nested(attribute) => return self.attribute(field, attribute),
            AttributeArg::Assign(key, path, span) => {
                self.open(field, "AttributeArg::Assign", *span);
                self.text("key", key);
                self.path("path", path);
            }
            AttributeArg::AssignLiteral(key, literal, span) => {
                self.open(field, "AttributeArg::AssignLiteral", *span);
                self.text("key", key);
                self.literal(literal);
            }
            AttributeArg::Call(name, args, span) => {
                self.open(field, "AttributeArg::Call", *span);
                self.text("name", name);
                for arg in args {
                    self.attribute_arg("args", arg);
                }
            }
        }
        self.close();
    }

    fn attributes(&mut self, attributes: &[Attribute]) {
        for attribute in attributes {
            self.attribute("attrs", attribute);
        }
    }

    fn generics(&mut self, generics: &[GenericParam]) {
        for param in generics {
            self.open("generics", "GenericParam", param.span);
            self.text("name", &param.name);
            match &param.kind {
                GenericParamKind::Type => self.word("kind", "Type"),
                GenericParamKind::Lifetime => self.word("kind", "Lifetime"),
                GenericParamKind::Const(ty) => {
                    self.word("kind", "Const");
                    self.ty("ty", ty);
                }
                GenericParamKind::ConstPack(ty) => {
                    self.word("kind", "ConstPack");
                    self.ty("ty", ty);
                }
                GenericParamKind::Dim => self.word("kind", "Dim"),
                GenericParamKind::Projection => self.word("kind", "Projection"),
            }
            self.tys("bounds", &param.bounds);
            self.close();
        }
    }

    fn params(&mut self, params: &[Param]) {
        for param in params {
            self.open("params", "Param", param.span);
            self.pat("pattern", &param.pattern);
            self.ty("ty", &param.ty);
            self.close();
        }
    }

    fn fn_decl(&mut self, field: &str, decl: &FnDecl) {
        self.open(field, "FnDecl", decl.span);
        self.text("name", &decl.name);
        self.flag("pub", decl.is_pub);
        self.flag("unsafe", decl.is_unsafe);
        self.flag("iter", decl.is_iter);
        self.flag("comptime", decl.is_comptime);
        if let Some(abi) = &decl.extern_abi {
            self.text("extern_abi", abi);
        }
        if let Some(splice) = &decl.name_splice {
            self.expr("name_splice", splice);
        }
        self.generics(&decl.generics);
        self.params(&decl.params);
        if let Some(ty) = &decl.return_ty {
            self.ty("return_ty", ty);
        }
        self.block("body", &decl.body);
        self.attributes(&decl.attrs);
        self.close();
    }

    fn fn_signature(&mut self, field: &str, signature: &FnSignature) {
        self.open(field, "FnSignature", signature.span);
        self.text("name", &signature.name);
        self.generics(&signature.generics);
        self.params(&signature.params);
        if let Some(ty) = &signature.return_ty {
            self.ty("return_ty", ty);
        }
        if let Some(body) = &signature.body {
            self.block("body", body);
        }
        self.attributes(&signature.attrs);
        self.close();
    }

    fn members(&mut self, methods: &[FnDecl], consts: &[ConstDecl], assoc_types: &[AssocTypeDecl]) {
        for method in methods {
            self.fn_decl("methods", method);
        }
        for decl in consts {
            self.const_decl("consts", decl);
        }
        self.assoc_types(assoc_types);
    }

    fn assoc_types(&mut self, assoc_types: &[AssocTypeDecl]) {
        for decl in assoc_types {
            self.open("assoc_types", "AssocTypeDecl", decl.span);
            self.text("name", &decl.name);
            self.tys("bounds", &decl.bounds);
            if let Some(ty) = &decl.default {
                self.ty("default", ty);
            }
            self.close();
        }
    }

    fn fields(&mut self, fields: &[FieldDecl]) {
        for decl in fields {
            self.open("fields", "FieldDecl", decl.span);
            self.text("name", &decl.name);
            self.flag("pub", decl.is_pub);
            self.ty("ty", &decl.ty);
            self.attributes(&decl.attrs);
            self.close();
        }
    }

    fn struct_decl(&mut self, field: &str, decl: &StructDecl) {
        self.open(field, "StructDecl", decl.span);
        self.text("name", &decl.name);
        self.flag("pub", decl.is_pub);
        self.flag("union", decl.is_union);
        self.generics(&decl.generics);
        self.fields(&decl.fields);
        self.members(&decl.methods, &decl.consts, &decl.assoc_types);
        self.attributes(&decl.attrs);
        self.close();
    }

    fn enum_decl(&mut self, field: &str, decl: &EnumDecl) {
        self.open(field, "EnumDecl", decl.span);
        self.text("name", &decl.name);
        self.flag("pub", decl.is_pub);
        self.generics(&decl.generics);
        for variant in &decl.variants {
            self.enum_variant("variants", variant);
        }
        self.members(&decl.methods, &decl.consts, &decl.assoc_types);
        self.attributes(&decl.attrs);
        self.close();
    }

    fn enum_variant(&mut self, field: &str, variant: &EnumVariant) {
        self.open(field, "EnumVariant", variant.span);
        self.text("name", &variant.name);
        match &variant.fields {
            VariantFields::Unit => self.word("fields", "Unit"),
            VariantFields::Tuple(tys) => {
                self.word("fields", "Tuple");
                self.tys("fields", tys);
            }
            VariantFields::Struct(fields) => {
                self.word("fields", "Struct");
                self.fields(fields);
            }
        }
        if let Some(value) = &variant.discriminant {
            self.expr("discriminant", value);
        }
        self.attributes(&variant.attrs);
        self.close();
    }

    fn trait_decl(&mut self, field: &str, decl: &TraitDecl) {
        self.open(field, "TraitDecl", decl.span);
        self.text("name", &decl.name);
        self.flag("pub", decl.is_pub);
        self.generics(&decl.generics);
        for method in &decl.methods {
            self.fn_signature("methods", method);
        }
        for constant in &decl.consts {
            self.const_decl("consts", constant);
        }
        self.assoc_types(&decl.assoc_types);
        self.attributes(&decl.attrs);
        self.close();
    }

    fn methods_block(&mut self, field: &str, block: &MethodsBlock) {
        self.open(field, "MethodsBlock", block.span);
        self.generics(&block.generics);
        self.ty("target", &block.target);
        if let Some(ty) = &block.trait_ref {
            self.ty("trait_ref", ty);
        }
        self.members(&block.methods, &block.consts, &block.assoc_types);
        self.attributes(&block.attrs);
        self.close();
    }

    fn use_decl(&mut self, field: &str, decl: &UseDecl) {
        self.open(field, "UseDecl", decl.span);
        self.path("path", &decl.path);
        if let Some(alias) = &decl.alias {
            self.text("alias", alias);
        }
        self.word(
            "kind",
            match decl.kind {
                UsePathKind::Plain => "Plain",
                UsePathKind::Domain => "Domain",
            },
        );
        self.close();
    }

    fn const_decl(&mut self, field: &str, decl: &ConstDecl) {
        self.open(field, "ConstDecl", decl.span);
        self.text("name", &decl.name);
        self.flag("pub", decl.is_pub);
        self.ty("ty", &decl.ty);
        self.expr("value", &decl.value);
        self.attributes(&decl.attrs);
        self.close();
    }

    fn extern_block(&mut self, field: &str, block: &ExternBlock) {
        self.open(field, "ExternBlock", block.span);
        self.text("abi", &block.abi);
        for function in &block.functions {
            self.fn_signature("functions", function);
        }
        self.attributes(&block.attrs);
        self.close();
    }

    fn block(&mut self, field: &str, block: &Block) {
        self.open(field, "Block", block.span);
        for statement in &block.stmts {
            match statement {
                Stmt::Let(statement) => {
                    self.open("stmts", "LetStmt", statement.span);
                    self.flag("mut", statement.mutable);
                    self.pat("pattern", &statement.pattern);
                    if let Some(ty) = &statement.ty {
                        self.ty("ty", ty);
                    }
                    if let Some(value) = &statement.value {
                        self.expr("value", value);
                    }
                    self.close();
                }
                Stmt::Expr(expr) => self.expr("stmts", expr),
                Stmt::Item(item) => self.item("stmts", item),
            }
        }
        if let Some(tail) = &block.tail {
            self.expr("tail", tail);
        }
        self.close();
    }

    fn exprs(&mut self, field: &str, exprs: &[Expr]) {
        for expr in exprs {
            self.expr(field, expr);
        }
    }

    fn arg_names(&mut self, names: &[ArgName]) {
        for name in names {
            self.open("names", "ArgName", name.span);
            self.word("index", &name.index.to_string());
            self.text("name", &name.name);
            self.close();
        }
    }

    fn match_arm(&mut self, field: &str, arm: &MatchArm) {
        self.open(field, "MatchArm", arm.span);
        self.pat("pattern", &arm.pattern);
        if let Some(guard) = &arm.guard {
            self.expr("guard", guard);
        }
        self.expr("body", &arm.body);
        self.close();
    }

    fn select_arm(&mut self, field: &str, arm: &SelectArm) {
        self.open(field, "SelectArm", arm.span);
        if let Some(binding) = &arm.binding {
            self.pat("binding", binding);
        }
        self.expr("operation", &arm.operation);
        self.block("body", &arm.body);
        self.close();
    }

    #[allow(clippy::too_many_lines, reason = "one case per kind of expression")]
    fn expr(&mut self, field: &str, expr: &Expr) {
        match expr {
            Expr::Literal(literal, span) => {
                self.open(field, "Expr::Literal", *span);
                self.literal(literal);
            }
            Expr::Ident(name, span) => {
                self.open(field, "Expr::Ident", *span);
                self.text("name", name);
            }
            Expr::Block(block) => return self.block(field, block),
            Expr::Unsafe(block, span) => {
                self.open(field, "Expr::Unsafe", *span);
                self.block("body", block);
            }
            Expr::If { condition, then_branch, else_branch, span } => {
                self.open(field, "Expr::If", *span);
                self.expr("condition", condition);
                self.block("then_branch", then_branch);
                if let Some(branch) = else_branch {
                    self.expr("else_branch", branch);
                }
            }
            Expr::Loop { body, span } => {
                self.open(field, "Expr::Loop", *span);
                self.block("body", body);
            }
            Expr::While { condition, body, span } => {
                self.open(field, "Expr::While", *span);
                self.expr("condition", condition);
                self.block("body", body);
            }
            Expr::Match { scrutinee, arms, span } => {
                self.open(field, "Expr::Match", *span);
                self.expr("scrutinee", scrutinee);
                for arm in arms {
                    self.match_arm("arms", arm);
                }
            }
            Expr::Call { callee, type_args, args, names, span } => {
                self.open(field, "Expr::Call", *span);
                self.expr("callee", callee);
                self.tys("type_args", type_args);
                self.exprs("args", args);
                self.arg_names(names);
            }
            Expr::MethodCall { receiver, method, name_span, type_args, args, names, span } => {
                self.open(field, "Expr::MethodCall", *span);
                self.text("method", method);
                self.place("name_span", *name_span);
                self.expr("receiver", receiver);
                self.tys("type_args", type_args);
                self.exprs("args", args);
                self.arg_names(names);
            }
            Expr::AssociatedCall { ty, function, name_span, args, names, called, span } => {
                self.open(field, "Expr::AssociatedCall", *span);
                self.text("function", function);
                self.place("name_span", *name_span);
                self.flag("called", *called);
                self.ty("ty", ty);
                self.exprs("args", args);
                self.arg_names(names);
            }
            Expr::Binary { op, left, right, span } => {
                self.open(field, "Expr::Binary", *span);
                self.word("op", &format!("{op:?}"));
                self.expr("left", left);
                self.expr("right", right);
            }
            Expr::Unary { op, expr, span } => {
                self.open(field, "Expr::Unary", *span);
                self.word("op", &format!("{op:?}"));
                self.expr("expr", expr);
            }
            Expr::Assign { target, value, op, span } => {
                self.open(field, "Expr::Assign", *span);
                if let Some(op) = op {
                    self.word("op", &format!("{op:?}"));
                }
                self.expr("target", target);
                self.expr("value", value);
            }
            Expr::Field { base, field: name, span } => {
                self.open(field, "Expr::Field", *span);
                self.text("field", name);
                self.expr("base", base);
            }
            Expr::Index { base, index, span } => {
                self.open(field, "Expr::Index", *span);
                self.expr("base", base);
                self.exprs("index", index);
            }
            Expr::Try { expr, span } => {
                self.open(field, "Expr::Try", *span);
                self.expr("expr", expr);
            }
            Expr::Cast { expr, ty, span } => {
                self.open(field, "Expr::Cast", *span);
                self.expr("expr", expr);
                self.ty("ty", ty);
            }
            Expr::Return(value, span) => {
                self.open(field, "Expr::Return", *span);
                if let Some(value) = value {
                    self.expr("value", value);
                }
            }
            Expr::Break(value, span) => {
                self.open(field, "Expr::Break", *span);
                if let Some(value) = value {
                    self.expr("value", value);
                }
            }
            Expr::Continue(span) => self.open(field, "Expr::Continue", *span),
            Expr::Spawn { expr, span } => {
                self.open(field, "Expr::Spawn", *span);
                self.expr("expr", expr);
            }
            Expr::Closure { is_move, params, body, span } => {
                self.open(field, "Expr::Closure", *span);
                self.flag("move", *is_move);
                for param in params {
                    self.open("params", "ClosureParam", param.span);
                    self.pat("pattern", &param.pattern);
                    if let Some(ty) = &param.ty {
                        self.ty("ty", ty);
                    }
                    self.close();
                }
                self.expr("body", body);
            }
            Expr::Select { arms, default, span } => {
                self.open(field, "Expr::Select", *span);
                for arm in arms {
                    self.select_arm("arms", arm);
                }
                if let Some(block) = default {
                    self.block("default", block);
                }
            }
            Expr::Comptime { expr, span } => {
                self.open(field, "Expr::Comptime", *span);
                self.expr("expr", expr);
            }
            Expr::Quote(body, span) => {
                self.open(field, "Expr::Quote", *span);
                match body.as_ref() {
                    QuoteBody::Item(item) => self.item("item", item),
                    QuoteBody::Expr(expr) => self.expr("expr", expr),
                    QuoteBody::Arm(arm) => self.match_arm("arm", arm),
                    QuoteBody::Field(name, value) => {
                        self.text("field", name);
                        self.expr("value", value);
                    }
                }
            }
            Expr::Splice(expr, span) => {
                self.open(field, "Expr::Splice", *span);
                self.expr("expr", expr);
            }
            Expr::Yield(value, span) => {
                self.open(field, "Expr::Yield", *span);
                self.expr("value", value);
            }
            Expr::StructLiteral { ty, fields, span } => {
                self.open(field, "Expr::StructLiteral", *span);
                self.ty("ty", ty);
                for (name, value) in fields {
                    self.expr(&format!("fields.{name}"), value);
                }
            }
            Expr::Borrow { mutable, expr, span } => {
                self.open(field, "Expr::Borrow", *span);
                self.flag("mut", *mutable);
                self.expr("expr", expr);
            }
            Expr::Tuple(items, span) => {
                self.open(field, "Expr::Tuple", *span);
                self.exprs("items", items);
            }
            Expr::Array(items, span) => {
                self.open(field, "Expr::Array", *span);
                self.exprs("items", items);
            }
            Expr::ArrayRepeat { value, len, span } => {
                self.open(field, "Expr::ArrayRepeat", *span);
                self.expr("value", value);
                self.ty("len", len);
            }
        }
        self.close();
    }

    fn pats(&mut self, field: &str, patterns: &[Pat]) {
        for pattern in patterns {
            self.pat(field, pattern);
        }
    }

    fn pat(&mut self, field: &str, pattern: &Pat) {
        match pattern {
            Pat::Ident(name, span) => {
                self.open(field, "Pat::Ident", *span);
                self.text("name", name);
            }
            Pat::Wildcard(span) => self.open(field, "Pat::Wildcard", *span),
            Pat::Literal(literal, span) => {
                self.open(field, "Pat::Literal", *span);
                self.literal(literal);
            }
            Pat::Tuple(items, span) => {
                self.open(field, "Pat::Tuple", *span);
                self.pats("items", items);
            }
            Pat::Struct { path, fields, rest, span } => {
                self.open(field, "Pat::Struct", *span);
                self.path("path", path);
                self.flag("rest", *rest);
                for (name, pattern) in fields {
                    self.pat(&format!("fields.{name}"), pattern);
                }
            }
            Pat::Enum { path, fields, span } => {
                self.open(field, "Pat::Enum", *span);
                self.path("path", path);
                self.pats("fields", fields);
            }
            Pat::Range { start, end, inclusive, span } => {
                self.open(field, "Pat::Range", *span);
                self.flag("inclusive", *inclusive);
                self.pat("start", start);
                self.pat("end", end);
            }
            Pat::Or(patterns, span) => {
                self.open(field, "Pat::Or", *span);
                self.pats("patterns", patterns);
            }
            Pat::Binding { name, pattern, span } => {
                self.open(field, "Pat::Binding", *span);
                self.text("name", name);
                self.pat("pattern", pattern);
            }
            Pat::Reference { mutable, pattern, span } => {
                self.open(field, "Pat::Reference", *span);
                self.flag("mut", *mutable);
                self.pat("pattern", pattern);
            }
            Pat::Splice(expr, span) => {
                self.open(field, "Pat::Splice", *span);
                self.expr("expr", expr);
            }
        }
        self.close();
    }

    fn tys(&mut self, field: &str, tys: &[Ty]) {
        for ty in tys {
            self.ty(field, ty);
        }
    }

    fn ty(&mut self, field: &str, ty: &Ty) {
        match ty {
            Ty::Path(path, span) => {
                self.open(field, "Ty::Path", *span);
                self.path("path", path);
            }
            Ty::Generic { path, args, span } => {
                self.open(field, "Ty::Generic", *span);
                self.path("path", path);
                self.tys("args", args);
            }
            Ty::Tuple(items, span) => {
                self.open(field, "Ty::Tuple", *span);
                self.tys("items", items);
            }
            Ty::Slice(ty, span) => {
                self.open(field, "Ty::Slice", *span);
                self.ty("ty", ty);
            }
            Ty::Array(items, span) => {
                self.open(field, "Ty::Array", *span);
                self.tys("items", items);
            }
            Ty::Borrow { mutable, lifetime, ty, span } => {
                self.open(field, "Ty::Borrow", *span);
                self.flag("mut", *mutable);
                if let Some(lifetime) = lifetime {
                    self.text("lifetime", lifetime);
                }
                self.ty("ty", ty);
            }
            Ty::RawPointer { mutable, ty, span } => {
                self.open(field, "Ty::RawPointer", *span);
                self.flag("mut", *mutable);
                self.ty("ty", ty);
            }
            Ty::Dyn { trait_path, args, span } => {
                self.open(field, "Ty::Dyn", *span);
                self.path("trait_path", trait_path);
                self.tys("args", args);
            }
            Ty::Fn { params, return_ty, extern_abi, is_unsafe, is_move, span } => {
                self.open(field, "Ty::Fn", *span);
                self.flag("unsafe", *is_unsafe);
                self.flag("move", *is_move);
                if let Some(abi) = extern_abi {
                    self.text("extern_abi", abi);
                }
                self.tys("params", params);
                if let Some(ty) = return_ty {
                    self.ty("return_ty", ty);
                }
            }
            Ty::Infer(span) => self.open(field, "Ty::Infer", *span),
            Ty::Never(span) => self.open(field, "Ty::Never", *span),
            Ty::Const(expr, span) => {
                self.open(field, "Ty::Const", *span);
                self.expr("expr", expr);
            }
            Ty::DynDim(span) => self.open(field, "Ty::DynDim", *span),
            Ty::Expand(name, span) => {
                self.open(field, "Ty::Expand", *span);
                self.text("name", name);
            }
            Ty::AssocBinding(name, ty, span) => {
                self.open(field, "Ty::AssocBinding", *span);
                self.text("name", name);
                self.ty("ty", ty);
            }
            Ty::Existential(name, span) => {
                self.open(field, "Ty::Existential", *span);
                self.text("name", name);
            }
            Ty::Splice(expr, span) => {
                self.open(field, "Ty::Splice", *span);
                self.expr("expr", expr);
            }
        }
        self.close();
    }
}
