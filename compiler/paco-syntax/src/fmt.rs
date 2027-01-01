//! AST-based code formatter for Paco.

use crate::ast::{
    AssocTypeDecl, Attribute, AttributeArg, BinaryOp, Block, ClosureParam, ConstDecl, EnumDecl, Expr, ExternBlock,
    FnDecl, GenericParam, GenericParamKind, Item, Literal, MatchArm, MethodsBlock, Module, OFFSET_OF, Param, Pat,
    QuoteBody, SPLICED_LIST, SPLICED_NAME, SPLICED_VARIANT, SelectArm, Stmt, StructDecl, TraitDecl, Ty, UnaryOp,
    UseDecl, VariantFields, base_method_name, written_name,
};
use crate::defaults::is_default_block;
use crate::escape::literal_chars;
use crate::lex::{Comment, Token, lex, lex_with_comments};
use crate::parse::{is_block_like, parse_float_literal};
use paco_diag::Reporter;
use paco_span::Span;

pub fn format_module(module: &Module, source: Option<&str>) -> String {
    let mut formatter = Formatter::new(source);
    formatter.format_module(module);
    formatter.output
}

/// Formats `module` and puts every comment in `comments` back where it was.
/// If the formatted text does not mean what the source does, or a comment has
/// no place in it, the source is returned unchanged.
pub fn format_module_with_comments(module: &Module, source: &str, comments: &[Comment]) -> String {
    let formatted = format_module(module, Some(source));
    let first = inject_comments(source, &formatted, comments);

    // Rule 7: formatting its own output must change nothing. A construct the
    // printer cannot yet round-trip (today, a `select` arm's block) falls back
    // to the source rather than emitting text that would change on the next
    // run.
    let mut check = Reporter::new();
    let file_id = comments.first().map_or(paco_span::FileId::ROOT, |comment| comment.span.file_id());
    let (tokens, output_comments) = lex_with_comments(&first, file_id, &mut check);
    if !check.has_errors()
        && let Ok(parsed) = crate::parse::parse_written_module(&tokens, &mut check)
    {
        let second = inject_comments(&first, &format_module(&parsed, Some(&first)), &output_comments);
        if second != first {
            return source.to_string();
        }
    }
    first
}

fn inject_comments(source: &str, formatted: &str, comments: &[Comment]) -> String {
    let file_id = comments.first().map_or(paco_span::FileId::ROOT, |comment| comment.span.file_id());
    let mut ignored = Reporter::new();
    let source_tokens = lex(source, file_id, &mut ignored);
    if source_tokens.iter().any(|token| token.kind == crate::lex::TokenKind::For) {
        // The parser desugars `for` into generated cursor locals and `$iter`;
        // reprinting that is not valid source yet, so a file using `for` is
        // left exactly as written. Comments and idempotence are preserved.
        return source.to_string();
    }
    let (output_tokens, _) = lex_with_comments(formatted, file_id, &mut ignored);
    let mut parses = Reporter::new();
    if crate::parse::parse_written_module(&output_tokens, &mut parses).is_err() || parses.has_errors() {
        return source.to_string();
    }
    if comments.is_empty() {
        let same = same_meaning(&source_tokens, &output_tokens);
        return if same { formatted.to_string() } else { source.to_string() };
    }
    let source_tokens = alignment_tokens(&source_tokens);
    let output_tokens = alignment_tokens(&output_tokens);
    if source_tokens.len() != output_tokens.len()
        || source_tokens
            .iter()
            .zip(&output_tokens)
            .any(|(left, right)| left.kind != right.kind || left.lexeme != right.lexeme)
    {
        return source.to_string();
    }

    let source_lines = line_starts(source);

    // Each comment belongs to the gap before the first token that starts at
    // or after its end.
    let mut groups: Vec<(usize, Vec<&Comment>)> = Vec::new();
    for comment in comments {
        let next = source_tokens
            .iter()
            .position(|token| token.span.start() >= comment.span.end())
            .unwrap_or(source_tokens.len() - 1);
        match groups.last_mut() {
            Some((existing, group)) if *existing == next => group.push(comment),
            _ => groups.push((next, vec![comment])),
        }
    }

    let mut result = String::new();
    let mut cursor = 0;
    for (next, group) in groups {
        let prev = next.checked_sub(1);
        let out_start = prev.map_or(0, |index| output_tokens[index].span.end());
        let out_end = output_tokens[next].span.start();
        if out_start < cursor || out_end < out_start {
            return source.to_string();
        }
        result.push_str(&formatted[cursor..out_start]);
        result.push_str(&gap_with_comments(
            &group,
            prev,
            next,
            &source_tokens,
            &output_tokens,
            &source_lines,
            source,
            formatted,
        ));
        cursor = out_end;
    }
    result.push_str(&formatted[cursor..]);
    result
}

/// Whether two files parse to the same tree and have the same words: names,
/// keywords and literals. The words catch what the tree does not hold, such as
/// an argument's label.
fn same_meaning(source: &[Token], output: &[Token]) -> bool {
    let tree = |tokens: &[Token]| {
        let module = crate::parse::parse_written_module(tokens, &mut Reporter::new()).ok()?;
        Some(without_spans(&format!("{module:?}")))
    };
    let words = |tokens: &[Token]| -> Vec<String> {
        let words = alignment_tokens(tokens).into_iter().map(|token| token.lexeme.to_string());
        words.filter(|word| word.contains(|ch: char| ch.is_alphanumeric() || matches!(ch, '_' | '"' | '\''))).collect()
    };
    words(source) == words(output) && tree(source).is_some_and(|source| tree(output) == Some(source))
}

/// Blanks the positions out of a tree's `Debug` text; they differ between any
/// two spellings of the same program.
fn without_spans(tree: &str) -> String {
    let mut kept = String::with_capacity(tree.len());
    let mut rest = tree;
    while let Some(at) = rest.find("Span { ") {
        kept.push_str(&rest[..at]);
        rest = rest[at..].find('}').map_or("", |end| &rest[at + end + 1..]);
    }
    kept.push_str(rest);
    kept
}

/// The tokens a formatted file must share with its source, less the ones the
/// formatter may drop.
fn alignment_tokens(tokens: &[Token]) -> Vec<&Token> {
    let mut aligned = Vec::with_capacity(tokens.len());
    for (index, token) in tokens.iter().enumerate() {
        // The parser discards a list's optional trailing comma, so the
        // formatter prints the closer without it; align the streams without
        // that comma rather than falling back for every such file.
        let trailing_comma = token.kind == crate::lex::TokenKind::Comma
            && tokens.get(index + 1).is_some_and(|next| {
                matches!(
                    next.kind,
                    crate::lex::TokenKind::RightParen
                        | crate::lex::TokenKind::RightBracket
                        | crate::lex::TokenKind::RightBrace
                        | crate::lex::TokenKind::Greater
                )
            });
        // `w: w` in a struct literal is printed as `w`.
        let repeats = |name: usize| {
            matches!(tokens.get(name..name + 3), Some([name, colon, value])
                if name.kind == crate::lex::TokenKind::Identifier
                    && colon.kind == crate::lex::TokenKind::Colon
                    && value.kind == name.kind
                    && value.lexeme == name.lexeme)
        };
        let shorthand = repeats(index) || index.checked_sub(1).is_some_and(repeats);
        if !trailing_comma && !shorthand {
            aligned.push(token);
        }
    }
    aligned
}

fn line_starts(text: &str) -> Vec<usize> {
    let mut starts = vec![0];
    starts.extend(text.char_indices().filter_map(|(index, ch)| (ch == '\n').then_some(index + 1)));
    starts
}

fn line_of(starts: &[usize], offset: usize) -> usize {
    starts.binary_search(&offset).unwrap_or_else(|index| index.saturating_sub(1))
}

fn indent_at(text: &str, offset: usize) -> &str {
    let start = text[..offset].rfind('\n').map_or(0, |index| index + 1);
    let line = &text[start..];
    let trimmed = line.trim_start_matches(' ');
    &line[..line.len() - trimmed.len()]
}

#[allow(clippy::too_many_arguments)]
fn gap_with_comments(
    comments: &[&Comment],
    prev: Option<usize>,
    next: usize,
    source_tokens: &[&Token],
    output_tokens: &[&Token],
    source_lines: &[usize],
    source: &str,
    formatted: &str,
) -> String {
    let next_indent = if output_tokens[next].kind == crate::lex::TokenKind::Eof {
        String::new()
    } else {
        let output_indent = indent_at(formatted, output_tokens[next].span.start());
        let source_indent = indent_at(source, source_tokens[next].span.start());
        let deeper = if source_indent.len() >= output_indent.len() { source_indent } else { output_indent };
        deeper.to_string()
    };
    // A comment before `}` is the last thing in the block, one level deeper
    // than the brace itself.
    let comment_indent = if output_tokens[next].kind == crate::lex::TokenKind::RightBrace {
        format!("{next_indent}    ")
    } else {
        next_indent.clone()
    };
    let prev_end = prev.map_or(0, |index| source_tokens[index].span.end());
    let first = comments[0];
    let trailing = prev.is_some()
        && line_of(source_lines, prev_end.saturating_sub(1)) == line_of(source_lines, first.span.start());

    let mut gap = String::new();
    if trailing {
        gap.push(' ');
        gap.push_str(&first.text);
    } else {
        if prev.is_some() {
            if line_of(source_lines, first.span.start()) > line_of(source_lines, prev_end.saturating_sub(1)) + 1 {
                gap.push_str("\n\n");
            } else {
                gap.push('\n');
            }
        }
        gap.push_str(&comment_indent);
        gap.push_str(&first.text);
    }

    for pair in comments.windows(2) {
        let previous = pair[0];
        let comment = pair[1];
        let same_line = line_of(source_lines, previous.span.end()) == line_of(source_lines, comment.span.start());
        if same_line {
            gap.push(' ');
        } else if line_of(source_lines, comment.span.start()) > line_of(source_lines, previous.span.end()) + 1 {
            gap.push_str("\n\n");
            gap.push_str(&comment_indent);
        } else {
            gap.push('\n');
            gap.push_str(&comment_indent);
        }
        gap.push_str(&comment.text);
    }

    let last = comments[comments.len() - 1];
    if output_tokens[next].kind != crate::lex::TokenKind::Eof {
        let next_line = line_of(source_lines, source_tokens[next].span.start());
        if next_line > line_of(source_lines, last.span.end()) {
            if next_line > line_of(source_lines, last.span.end()) + 1 {
                gap.push_str("\n\n");
            } else {
                gap.push('\n');
            }
            gap.push_str(&next_indent);
        } else {
            gap.push(' ');
        }
    } else {
        gap.push('\n');
    }
    gap
}

/// Renders one standalone `Item` (no `source`-based comment/whitespace
/// preservation) — used to pretty-print a `phase-9-comptime` `Code` value's
/// spliced content, e.g. for tests and future diagnostics referencing
/// generated code.
pub fn format_item(item: &Item) -> String {
    let mut formatter = Formatter::new(None);
    formatter.format_item(item);
    formatter.output
}

/// Renders one type as it is written in source.
pub fn format_ty(ty: &Ty) -> String {
    let mut formatter = Formatter::new(None);
    formatter.format_ty(ty);
    formatter.output
}

/// Renders one standalone `Expr`, for the same `Code`-value use case as
/// [`format_item`].
pub fn format_expr(expr: &Expr) -> String {
    let mut formatter = Formatter::new(None);
    formatter.format_expr(expr);
    formatter.output
}

/// Renders a `Code` value's content: an item, an expression, a match arm
/// or a struct-literal field.
pub fn format_quote_body(body: &QuoteBody) -> String {
    let mut formatter = Formatter::new(None);
    formatter.format_quote_body(body);
    formatter.output
}

struct Formatter<'a> {
    output: String,
    indent_level: usize,
    source: Option<&'a str>,
    /// In the header of an `if`, `while` or `match`, outside any brackets, where
    /// a struct literal needs parentheses of its own.
    in_header: bool,
}

impl<'a> Formatter<'a> {
    fn new(source: Option<&'a str>) -> Self {
        Self { output: String::new(), indent_level: 0, source, in_header: false }
    }

    fn write(&mut self, s: &str) {
        self.output.push_str(s);
    }

    /// A parser-generated `for` cursor's `$paco_for_...` name is not valid
    /// source. The formatter prints it with a valid, still-unlikely prefix so
    /// `paco fmt` output parses again and formatting is idempotent.
    fn write_name(&mut self, name: &str) {
        if let Some(rest) = name.strip_prefix("$paco_for_") {
            self.output.push_str("__paco_for_");
            self.output.push_str(rest);
        } else {
            self.output.push_str(name);
        }
    }

    fn write_indent(&mut self) {
        for _ in 0..self.indent_level {
            self.output.push_str("    ");
        }
    }

    fn newline(&mut self) {
        self.output.push('\n');
    }

    fn indent(&mut self) {
        self.indent_level += 1;
    }

    fn dedent(&mut self) {
        if self.indent_level > 0 {
            self.indent_level -= 1;
        }
    }

    fn format_module(&mut self, module: &Module) {
        if let Some(decl) = &module.name {
            self.write("module ");
            self.write(&decl.name);
            self.write(";");
            if !module.items.is_empty() {
                self.newline();
                self.newline();
            }
        }
        let written = |item: &&Item| !matches!(item, Item::Methods(block) if is_default_block(block));
        for (i, item) in module.items.iter().filter(written).enumerate() {
            if i > 0 {
                self.newline();
                self.newline();
            }
            self.format_item(item);
        }
        if !self.output.is_empty() && !self.output.ends_with('\n') {
            self.newline();
        }
    }

    fn format_item(&mut self, item: &Item) {
        match item {
            Item::Fn(fn_decl) => self.format_fn_decl(fn_decl),
            Item::Struct(struct_decl) => self.format_struct_decl(struct_decl),
            Item::Enum(enum_decl) => self.format_enum_decl(enum_decl),
            Item::Trait(trait_decl) => self.format_trait_decl(trait_decl),
            Item::Methods(methods_block) => self.format_methods_block(methods_block),
            Item::Use(use_decl) => self.format_use_decl(use_decl),
            Item::Const(const_decl) => self.format_const_decl(const_decl),
            Item::Extern(extern_block) => self.format_extern_block(extern_block),
        }
    }

    /// Each attribute on a line of its own, above what it applies to.
    fn format_attributes(&mut self, attrs: &[Attribute]) {
        for attr in attrs {
            self.write_indent();
            self.format_attribute(attr);
            self.newline();
        }
    }

    fn format_attribute(&mut self, attr: &Attribute) {
        self.write("#[");
        self.write(&attr.name);
        if !attr.args.is_empty() {
            self.format_attribute_args(&attr.args);
        }
        self.write("]");
    }

    fn format_attribute_args(&mut self, args: &[AttributeArg]) {
        self.write("(");
        for (i, arg) in args.iter().enumerate() {
            if i > 0 {
                self.write(", ");
            }
            match arg {
                AttributeArg::Literal(literal, span) => self.format_literal(literal, *span),
                AttributeArg::Path(path, _) => self.write(&written_name(&path.join("::"))),
                AttributeArg::Nested(nested) => self.format_attribute(nested),
                AttributeArg::Assign(key, path, _) => {
                    self.write(key);
                    self.write(" = ");
                    self.write(&written_name(&path.join("::")));
                }
                AttributeArg::AssignLiteral(key, literal, span) => {
                    self.write(key);
                    self.write(" = ");
                    self.format_literal(literal, self.assigned_span(*span));
                }
                AttributeArg::Call(name, args, _) => {
                    self.write(name);
                    self.format_attribute_args(args);
                }
            }
        }
        self.write(")");
    }

    /// What the source has at `span`; empty when there is no source.
    fn source_text(&self, span: Span) -> &'a str {
        self.source.and_then(|source| source.get(span.start()..span.end())).unwrap_or_default()
    }

    /// The span of `value` in an attribute's `key = value`.
    fn assigned_span(&self, span: Span) -> Span {
        let text = self.source_text(span);
        let value = text.split_once('=').map_or(text, |(_, value)| value.trim_start());
        Span::new(span.file_id(), span.end() - value.len(), span.end())
    }

    fn format_pub(&mut self, is_pub: bool) {
        if is_pub {
            self.write("pub ");
        }
    }

    fn format_extern_block(&mut self, extern_block: &ExternBlock) {
        self.format_attributes(&extern_block.attrs);
        self.write_indent();
        self.write("extern \"");
        self.write(&extern_block.abi);
        self.write("\" {");
        self.newline();
        self.indent();

        for signature in &extern_block.functions {
            self.format_attributes(&signature.attrs);
            self.write_indent();
            self.write("fn ");
            self.write(&signature.name);
            self.write("(");
            for (i, param) in signature.params.iter().enumerate() {
                if i > 0 {
                    self.write(", ");
                }
                self.format_param(param);
            }
            self.write(")");
            if let Some(ref ret_ty) = signature.return_ty {
                self.write(" -> ");
                self.format_ty(ret_ty);
            }
            self.write(";");
            self.newline();
        }

        self.dedent();
        self.write_indent();
        self.write("}");
    }

    fn format_const_decl(&mut self, const_decl: &ConstDecl) {
        self.format_attributes(&const_decl.attrs);
        self.write_indent();
        self.format_pub(const_decl.is_pub);
        self.write("const ");
        self.write(&const_decl.name);
        self.write(": ");
        self.format_ty(&const_decl.ty);
        self.write(" = ");
        self.format_expr(&const_decl.value);
        self.write(";");
    }

    fn format_use_decl(&mut self, use_decl: &UseDecl) {
        self.write_indent();
        self.write("use ");
        self.write(&use_decl.path.join("::"));
        if let Some(alias) = &use_decl.alias {
            self.write(" as ");
            self.write(alias);
        }
        self.write(";");
    }

    /// ` where T::Item: A + B`, the bounds that have no parameter to follow.
    fn format_where(&mut self, generics: &[GenericParam]) {
        let projections = generics.iter().filter(|param| param.kind == GenericParamKind::Projection);
        for (i, param) in projections.enumerate() {
            self.write(if i == 0 { " where " } else { ", " });
            self.write(&param.name);
            self.format_param_bounds(param);
        }
    }

    fn format_param_bounds(&mut self, param: &GenericParam) {
        for (index, bound) in param.bounds.iter().enumerate() {
            self.write(if index == 0 { ": " } else { " + " });
            self.format_ty(bound);
        }
    }

    fn format_generics(&mut self, generics: &[GenericParam]) {
        let generics: Vec<_> = generics.iter().filter(|param| param.kind != GenericParamKind::Projection).collect();
        if generics.is_empty() {
            return;
        }
        self.write("<");
        for (i, param) in generics.into_iter().enumerate() {
            if i > 0 {
                self.write(", ");
            }
            match &param.kind {
                GenericParamKind::Type => {
                    self.write(&param.name);
                    self.format_param_bounds(param);
                }
                GenericParamKind::Lifetime => {
                    self.write("'");
                    self.write(&param.name);
                }
                GenericParamKind::Dim => {
                    self.write("dim ");
                    self.write(&param.name);
                }
                GenericParamKind::Const(ty) | GenericParamKind::ConstPack(ty) => {
                    self.write("const ");
                    self.write(&param.name);
                    self.write(": ");
                    self.format_ty(ty);
                    if param.is_pack() {
                        self.write("...");
                    }
                }
                GenericParamKind::Projection => {}
            }
        }
        self.write(">");
    }

    fn format_fn_decl(&mut self, fn_decl: &FnDecl) {
        self.format_fn(fn_decl, fn_decl.is_pub);
    }

    fn format_fn(&mut self, fn_decl: &FnDecl, is_pub: bool) {
        self.format_attributes(&fn_decl.attrs);
        self.write_indent();
        self.format_pub(is_pub);
        if fn_decl.is_comptime {
            self.write("comptime ");
        }
        if fn_decl.is_iter {
            self.write("iter ");
        }
        if fn_decl.is_unsafe {
            self.write("unsafe ");
        }
        if let Some(abi) = &fn_decl.extern_abi {
            self.write("extern \"");
            self.write(abi);
            self.write("\" ");
        }
        self.write("fn ");
        match &fn_decl.name_splice {
            Some(splice) => {
                self.write("#(");
                self.format_expr(splice);
                self.write(")");
            }
            None => self.write(base_method_name(&fn_decl.name)),
        }
        self.format_generics(&fn_decl.generics);
        self.write("(");
        for (i, param) in fn_decl.params.iter().enumerate() {
            if i > 0 {
                self.write(", ");
            }
            self.format_param(param);
        }
        self.write(")");
        if let Some(ref ret_ty) = fn_decl.return_ty {
            self.write(" -> ");
            self.format_ty(ret_ty);
        }
        self.format_where(&fn_decl.generics);
        self.write(" ");
        self.format_block(&fn_decl.body);
    }

    #[allow(clippy::collapsible_if, clippy::collapsible_match)]
    fn format_param(&mut self, param: &Param) {
        if let Pat::Ident(ref name, _) = param.pattern {
            if name == "self" {
                match &param.ty {
                    Ty::Borrow { mutable, lifetime, ty, .. } => {
                        if let Ty::Path(path, _) = &**ty {
                            if path.as_slice() == ["Self"] {
                                self.write("&");
                                if let Some(lifetime) = lifetime {
                                    self.write("'");
                                    self.write(lifetime);
                                    self.write(" ");
                                }
                                if *mutable {
                                    self.write("mut ");
                                }
                                self.write("self");
                                return;
                            }
                        }
                    }
                    Ty::Path(path, _) => {
                        if path.as_slice() == ["Self"] {
                            self.write("self");
                            return;
                        }
                    }
                    _ => {}
                }
            }
        }
        self.format_pat(&param.pattern);
        self.write(": ");
        self.format_ty(&param.ty);
    }

    fn format_struct_decl(&mut self, struct_decl: &StructDecl) {
        self.format_attributes(&struct_decl.attrs);
        self.write_indent();
        self.format_pub(struct_decl.is_pub);
        self.write(if struct_decl.is_union { "union " } else { "struct " });
        self.write(&struct_decl.name);
        self.format_generics(&struct_decl.generics);
        self.format_where(&struct_decl.generics);
        self.write(" {");
        self.newline();
        self.indent();

        for field in &struct_decl.fields {
            self.format_attributes(&field.attrs);
            self.write_indent();
            self.format_pub(field.is_pub);
            self.write(&field.name);
            self.write(": ");
            self.format_ty(&field.ty);
            self.write(",");
            self.newline();
        }

        self.format_assoc_types(&struct_decl.assoc_types);
        if !struct_decl.methods.is_empty() {
            if !struct_decl.fields.is_empty() || !struct_decl.assoc_types.is_empty() {
                self.newline();
            }
            for (i, method) in struct_decl.methods.iter().enumerate() {
                if i > 0 {
                    self.newline();
                }
                self.format_fn_decl(method);
                self.newline();
            }
        }
        for constant in &struct_decl.consts {
            self.format_const_decl(constant);
            self.newline();
        }

        self.dedent();
        self.write_indent();
        self.write("}");
    }

    fn format_assoc_types(&mut self, assoc_types: &[AssocTypeDecl]) {
        for assoc_type in assoc_types {
            self.write_indent();
            self.write("type ");
            self.write(&assoc_type.name);
            for (index, bound) in assoc_type.bounds.iter().enumerate() {
                self.write(if index == 0 { ": " } else { " + " });
                self.format_ty(bound);
            }
            if let Some(default) = &assoc_type.default {
                self.write(" = ");
                self.format_ty(default);
            }
            self.write(";");
            self.newline();
        }
    }

    fn format_enum_decl(&mut self, enum_decl: &EnumDecl) {
        self.format_attributes(&enum_decl.attrs);
        self.write_indent();
        self.format_pub(enum_decl.is_pub);
        self.write("enum ");
        self.write(&enum_decl.name);
        self.format_generics(&enum_decl.generics);
        self.format_where(&enum_decl.generics);
        self.write(" {");
        self.newline();
        self.indent();

        for variant in &enum_decl.variants {
            self.format_attributes(&variant.attrs);
            self.write_indent();
            self.write(&variant.name);
            match &variant.fields {
                VariantFields::Unit => {}
                VariantFields::Tuple(tys) => {
                    self.write("(");
                    for (j, ty) in tys.iter().enumerate() {
                        if j > 0 {
                            self.write(", ");
                        }
                        self.format_ty(ty);
                    }
                    self.write(")");
                }
                VariantFields::Struct(fields) => {
                    self.write(" {");
                    self.newline();
                    self.indent();
                    for (j, field) in fields.iter().enumerate() {
                        self.format_attributes(&field.attrs);
                        self.write_indent();
                        self.format_pub(field.is_pub);
                        self.write(&field.name);
                        self.write(": ");
                        self.format_ty(&field.ty);
                        if j < fields.len() - 1 {
                            self.write(",");
                        }
                        self.newline();
                    }
                    self.dedent();
                    self.write_indent();
                    self.write("}");
                }
            }
            if let Some(discriminant) = &variant.discriminant {
                self.write(" = ");
                self.format_expr(discriminant);
            }
            self.write(",");
            self.newline();
        }

        if !enum_decl.methods.is_empty() {
            if !enum_decl.variants.is_empty() {
                self.newline();
            }
            for (i, method) in enum_decl.methods.iter().enumerate() {
                if i > 0 {
                    self.newline();
                }
                self.format_fn_decl(method);
                self.newline();
            }
        }
        for constant in &enum_decl.consts {
            self.format_const_decl(constant);
            self.newline();
        }
        self.format_assoc_types(&enum_decl.assoc_types);

        self.dedent();
        self.write_indent();
        self.write("}");
    }

    fn format_trait_decl(&mut self, trait_decl: &TraitDecl) {
        self.format_attributes(&trait_decl.attrs);
        self.write_indent();
        self.format_pub(trait_decl.is_pub);
        self.write("trait ");
        self.write(&trait_decl.name);
        self.format_generics(&trait_decl.generics);
        self.format_where(&trait_decl.generics);
        self.write(" {");
        self.newline();
        self.indent();

        self.format_assoc_types(&trait_decl.assoc_types);
        for (i, method) in trait_decl.methods.iter().enumerate() {
            if i > 0 || !trait_decl.assoc_types.is_empty() {
                self.newline();
            }
            self.format_attributes(&method.attrs);
            self.write_indent();
            self.write("fn ");
            self.write(&method.name);
            self.format_generics(&method.generics);
            self.write("(");
            for (j, param) in method.params.iter().enumerate() {
                if j > 0 {
                    self.write(", ");
                }
                self.format_param(param);
            }
            self.write(")");
            if let Some(ref ret_ty) = method.return_ty {
                self.write(" -> ");
                self.format_ty(ret_ty);
            }
            self.format_where(&method.generics);
            match &method.body {
                Some(body) => {
                    self.write(" ");
                    self.format_block(body);
                }
                None => self.write(";"),
            }
            self.newline();
        }
        for constant in &trait_decl.consts {
            self.format_const_decl(constant);
            self.newline();
        }

        self.dedent();
        self.write_indent();
        self.write("}");
    }

    fn format_methods_block(&mut self, methods_block: &MethodsBlock) {
        self.format_attributes(&methods_block.attrs);
        self.write_indent();
        self.write("methods");
        self.format_generics(&methods_block.generics);
        self.write(" ");
        self.format_ty(&methods_block.target);
        if let Some(trait_ref) = &methods_block.trait_ref {
            self.write(": ");
            self.format_ty(trait_ref);
        }
        self.format_where(&methods_block.generics);
        if methods_block.methods.is_empty()
            && methods_block.consts.is_empty()
            && methods_block.assoc_types.is_empty()
            && methods_block.trait_ref.is_some()
        {
            self.write(" {}");
            return;
        }
        self.write(" {");
        self.newline();
        self.indent();

        self.format_assoc_types(&methods_block.assoc_types);
        if !methods_block.assoc_types.is_empty() && !methods_block.methods.is_empty() {
            self.newline();
        }
        for (i, method) in methods_block.methods.iter().enumerate() {
            if i > 0 {
                self.newline();
            }
            // A qualified block's methods are as visible as the trait and take no `pub`.
            self.format_fn(method, method.is_pub && methods_block.trait_ref.is_none());
            self.newline();
        }
        for constant in &methods_block.consts {
            self.format_const_decl(constant);
            self.newline();
        }

        self.dedent();
        self.write_indent();
        self.write("}");
    }

    fn format_block(&mut self, block: &Block) {
        self.bracketed("{", "}", |f| f.format_statements(block));
    }

    fn format_statements(&mut self, block: &Block) {
        if block.stmts.is_empty() && block.tail.is_none() {
            return;
        }
        self.newline();
        self.indent();

        for (i, stmt) in block.stmts.iter().enumerate() {
            let is_last = i + 1 == block.stmts.len() && block.tail.is_none();
            self.format_stmt(stmt, is_last);
        }
        if let Some(ref tail) = block.tail {
            self.write_indent();
            self.format_expr(tail);
            self.newline();
        }

        self.dedent();
        self.write_indent();
    }

    fn format_stmt(&mut self, stmt: &Stmt, is_last: bool) {
        match stmt {
            Stmt::Let(let_stmt) => {
                self.write_indent();
                self.write("let ");
                if let_stmt.mutable {
                    self.write("mut ");
                }
                self.format_pat(&let_stmt.pattern);
                if let Some(ref ty) = let_stmt.ty {
                    self.write(": ");
                    self.format_ty(ty);
                }
                if let Some(ref value) = let_stmt.value {
                    self.write(" = ");
                    self.format_expr(value);
                }
                self.write(";");
                self.newline();
            }
            Stmt::Expr(expr) => {
                self.write_indent();
                self.format_expr(expr);
                if is_last || !is_block_like(expr) {
                    self.write(";");
                }
                self.newline();
            }
            Stmt::Item(item) => {
                self.format_item(item);
                self.newline();
            }
        }
    }

    fn format_literal(&mut self, lit: &Literal, span: Span) {
        match lit {
            Literal::Int(n) => {
                let text = self.int_literal_source(*n, span);
                self.write(&text);
            }
            Literal::Float(f) => {
                let source = self.source_text(span);
                if parse_float_literal(source) == Some(*f) {
                    let source = source.to_string();
                    self.write(&source);
                    return;
                }
                let s = f.to_string();
                if s.contains('.') || s.contains('e') || s.contains('E') {
                    self.write(&s);
                } else {
                    self.write(&format!("{}.0", s));
                }
            }
            Literal::Bool(b) => self.write(if *b { "true" } else { "false" }),
            Literal::String(s) => self.format_quoted(s, '"', span),
            Literal::Char(c) => self.format_quoted(c.encode_utf8(&mut [0; 4]), '\'', span),
        }
    }

    /// A string or `char` literal, in its own source text when that is
    /// available, so an escape stays as it was written.
    fn format_quoted(&mut self, value: &str, quote: char, span: Span) {
        let source = self.source_text(span);
        if source.starts_with(quote) && literal_chars(source, quote).eq(value.chars()) {
            self.write(source);
            return;
        }
        self.output.push(quote);
        for ch in value.chars() {
            match ch {
                '\n' => self.write("\\n"),
                '\r' => self.write("\\r"),
                '\t' => self.write("\\t"),
                '\0' => self.write("\\0"),
                '\\' => self.write("\\\\"),
                _ if ch == quote => {
                    self.write("\\");
                    self.output.push(ch);
                }
                _ => self.output.push(ch),
            }
        }
        self.output.push(quote);
    }

    /// An integer literal's own source text (`0xFF`, `1_000_000`), so its
    /// base and separators survive formatting instead of being replaced by
    /// `n`'s plain decimal digits. Falls back to the decimal form when no
    /// original source is available, or when the span's text doesn't
    /// re-parse to `n` (a mismatch that should never happen, but a
    /// formatter must never silently emit a different value than the one
    /// it read).
    fn int_literal_source(&self, n: i128, span: Span) -> String {
        if let Some(src) = self.source
            && span.end() <= src.len()
            && let Some(text) = src.get(span.start()..span.end())
        {
            // A negative literal is one node only in a pattern.
            let (sign, digits) = match text.strip_prefix('-') {
                Some(digits) => ("-", digits.trim_start()),
                None => ("", text),
            };
            let magnitude = if sign.is_empty() { n } else { -n };
            if crate::parse::parse_int_literal(digits) == Ok(magnitude) {
                return format!("{sign}{digits}");
            }
        }
        n.to_string()
    }

    fn format_pat(&mut self, pat: &Pat) {
        match pat {
            Pat::Ident(name, _) => self.write_name(name),
            Pat::Wildcard(_) => self.write("_"),
            Pat::Literal(lit, span) => self.format_literal(lit, *span),
            Pat::Tuple(pats, _) => {
                self.write("(");
                for (i, p) in pats.iter().enumerate() {
                    if i > 0 {
                        self.write(", ");
                    }
                    self.format_pat(p);
                }
                self.write(")");
            }
            Pat::Struct { path, fields, rest, .. } => {
                self.write(&written_name(&path.join("::")));
                self.write(" { ");
                for (i, (name, p)) in fields.iter().enumerate() {
                    if i > 0 {
                        self.write(", ");
                    }
                    self.write(name);
                    if !matches!(p, Pat::Ident(bound, _) if bound == name) {
                        self.write(": ");
                        self.format_pat(p);
                    }
                }
                if *rest {
                    self.write(if fields.is_empty() { ".." } else { ", .." });
                }
                self.write(" }");
            }
            Pat::Enum { path, fields, .. } => {
                self.write(&written_name(&path.join("::")));
                if !fields.is_empty() {
                    self.write("(");
                    for (i, p) in fields.iter().enumerate() {
                        if i > 0 {
                            self.write(", ");
                        }
                        self.format_pat(p);
                    }
                    self.write(")");
                }
            }
            Pat::Range { start, end, inclusive, .. } => {
                self.format_pat(start);
                if *inclusive {
                    self.write("..=");
                } else {
                    self.write("..");
                }
                self.format_pat(end);
            }
            Pat::Or(pats, _) => {
                for (i, p) in pats.iter().enumerate() {
                    if i > 0 {
                        self.write(" | ");
                    }
                    self.format_pat(p);
                }
            }
            Pat::Binding { name, pattern, .. } => {
                self.write(name);
                self.write("@");
                self.format_pat(pattern);
            }
            Pat::Reference { mutable, pattern, .. } => {
                self.write(if *mutable { "&mut " } else { "&" });
                self.format_pat(pattern);
            }
            Pat::Splice(splice, _) => self.format_expr(splice),
        }
    }

    /// `[first; len]`, a type or a literal.
    fn format_array(&mut self, first: impl FnOnce(&mut Self), len: &Ty) {
        self.write("[");
        first(self);
        self.write("; ");
        self.format_ty(len);
        self.write("]");
    }

    fn format_ty_args(&mut self, args: &[Ty]) {
        self.write("<");
        for (i, arg) in args.iter().enumerate() {
            if i > 0 {
                self.write(", ");
            }
            self.format_ty(arg);
        }
        self.write(">");
    }

    fn format_ty(&mut self, ty: &Ty) {
        match ty {
            Ty::Path(path, _) => self.write(&written_name(&path.join("::"))),
            Ty::Generic { path, args, .. } => {
                self.write(&written_name(&path.join("::")));
                self.format_ty_args(args);
            }
            Ty::Tuple(tys, _) => {
                self.write("(");
                for (i, t) in tys.iter().enumerate() {
                    if i > 0 {
                        self.write(", ");
                    }
                    self.format_ty(t);
                }
                self.write(")");
            }
            Ty::Slice(inner, _) => {
                self.write("[]");
                self.format_ty(inner);
            }
            Ty::Array(args, _) => self.format_array(|this| this.format_ty(&args[0]), &args[1]),
            Ty::Borrow { mutable, lifetime, ty: inner, .. } => {
                self.write("&");
                if let Some(lt) = lifetime {
                    self.write("'");
                    self.write(lt);
                    self.write(" ");
                }
                if *mutable {
                    self.write("mut ");
                }
                self.format_ty(inner);
            }
            Ty::RawPointer { mutable, ty: inner, .. } => {
                self.write(if *mutable { "*mut " } else { "*const " });
                self.format_ty(inner);
            }
            Ty::Dyn { trait_path, args, .. } => {
                self.write("dyn ");
                self.write(&trait_path.join("::"));
                if !args.is_empty() {
                    self.format_ty_args(args);
                }
            }
            Ty::Fn { params, return_ty, extern_abi, is_unsafe, is_move, .. } => {
                if *is_move {
                    self.write("move ");
                }
                if *is_unsafe {
                    self.write("unsafe ");
                }
                if let Some(abi) = extern_abi {
                    self.write("extern \"");
                    self.write(abi);
                    self.write("\" ");
                }
                self.write("fn(");
                for (i, param) in params.iter().enumerate() {
                    if i > 0 {
                        self.write(", ");
                    }
                    self.format_ty(param);
                }
                self.write(")");
                if let Some(ret) = return_ty {
                    self.write(" -> ");
                    self.format_ty(ret);
                }
            }
            Ty::Infer(_) => self.write("_"),
            Ty::Never(_) => self.write("!"),
            Ty::Const(expr, _) => self.format_expr(expr),
            Ty::DynDim(_) => self.write("Dyn"),
            Ty::Existential(name, _) => {
                self.write("?");
                self.write(name);
            }
            Ty::Expand(name, _) => {
                self.write(name);
                self.write("...");
            }
            Ty::AssocBinding(name, ty, _) => {
                self.write(name);
                self.write(" = ");
                self.format_ty(ty);
            }
            Ty::Splice(expr, _) => {
                self.bracketed("#(", ")", |f| f.format_expr(expr));
            }
        }
    }

    fn format_expr_with_precedence(&mut self, expr: &Expr, parent_prec: u8) {
        let prec = expr_precedence(expr);
        if prec < parent_prec {
            self.bracketed("(", ")", |f| f.format_expr(expr));
        } else {
            self.format_expr(expr);
        }
    }

    /// The expression before the body of an `if`, `while` or `match`.
    fn format_header(&mut self, expr: &Expr) {
        let outer = std::mem::replace(&mut self.in_header, true);
        self.format_expr(expr);
        self.in_header = outer;
    }

    /// What is printed between a pair of brackets, where a struct literal needs
    /// no parentheses.
    fn bracketed(&mut self, open: &str, close: &str, print: impl FnOnce(&mut Self)) {
        let outer = std::mem::replace(&mut self.in_header, false);
        self.write(open);
        print(self);
        self.write(close);
        self.in_header = outer;
    }

    fn format_list(&mut self, items: &[Expr]) {
        for (i, item) in items.iter().enumerate() {
            if i > 0 {
                self.write(", ");
            }
            self.format_expr(item);
        }
    }

    fn format_expr(&mut self, expr: &Expr) {
        match expr {
            Expr::Literal(lit, span) => self.format_literal(lit, *span),
            Expr::Ident(name, _) => self.write_name(name),
            Expr::Block(block) => self.format_block(block),
            Expr::Unsafe(block, _) => {
                self.write("unsafe ");
                self.format_block(block);
            }
            Expr::If { condition, then_branch, else_branch, .. } => {
                self.format_if(condition, then_branch, else_branch.as_deref())
            }
            Expr::Loop { body, .. } => {
                self.write("loop ");
                self.format_block(body);
            }
            Expr::While { condition, body, .. } => {
                self.write("while ");
                self.format_header(condition);
                self.write(" ");
                self.format_block(body);
            }
            Expr::Match { scrutinee, arms, .. } => self.format_match(scrutinee, arms),
            Expr::Tuple(items, _) => self.bracketed("(", ")", |f| f.format_list(items)),
            Expr::Array(items, _) => self.bracketed("[", "]", |f| f.format_list(items)),
            Expr::ArrayRepeat { value, len, .. } => self.format_array(|this| this.format_expr(value), len),
            Expr::Call { callee, type_args, args, .. } => self.format_call(callee, type_args, args),
            Expr::MethodCall { receiver, method, type_args, args, .. } => {
                self.format_expr_with_precedence(receiver, 12);
                self.write(".");
                self.write(method);
                self.format_call_arguments(type_args, args);
            }
            Expr::AssociatedCall { ty, function, args, called, .. } => {
                self.format_associated_call(ty, function, args, *called)
            }
            Expr::Binary { op, left, right, .. } => self.format_binary(op, left, right),
            Expr::Unary { op, expr, .. } => {
                self.write(unary_op_str(op));
                self.format_expr_with_precedence(expr, 11);
            }
            Expr::Assign { target, value, op, .. } => {
                let prec = 1;
                self.format_expr_with_precedence(target, prec + 1);
                // A compound assignment's value is `target op rhs`; print the `rhs`.
                let value = match (op, value.as_ref()) {
                    (Some(op), Expr::Binary { right, .. }) => {
                        self.write(&format!(" {}= ", bin_op_str(op)));
                        right
                    }
                    _ => {
                        self.write(" = ");
                        value
                    }
                };
                self.format_expr_with_precedence(value, prec);
            }
            Expr::Field { base, field, .. } => {
                self.format_expr_with_precedence(base, 12);
                self.write(".");
                self.write(field);
            }
            Expr::Index { base, index, .. } => self.format_index(base, index),
            Expr::Try { expr, .. } => {
                self.format_expr_with_precedence(expr, 12);
                self.write("?");
            }
            Expr::Cast { expr, ty, .. } => {
                self.format_expr_with_precedence(expr, 11);
                self.write(" as ");
                self.format_ty(ty);
            }
            Expr::Return(val, _) => self.format_return(val.as_deref()),
            Expr::Break(val, _) => self.format_break(val.as_deref()),
            Expr::Continue(_) => {
                self.write("continue");
            }
            Expr::Spawn { expr, .. } => {
                self.write("spawn ");
                self.format_expr(expr);
            }
            Expr::Closure { is_move, params, body, .. } => self.format_closure(*is_move, params, body),
            Expr::Select { arms, default, .. } => self.format_select(arms, default.as_ref()),
            Expr::Comptime { expr, .. } => {
                self.write("comptime ");
                self.format_expr(expr);
            }
            Expr::Quote(body, _) => self.format_quote(body),
            Expr::Splice(expr, _) => {
                self.bracketed("#(", ")", |f| f.format_expr(expr));
            }
            Expr::Yield(expr, _) => {
                self.write("yield ");
                self.format_expr(expr);
            }
            Expr::StructLiteral { ty, fields, .. } if self.in_header => {
                self.bracketed("(", ")", |f| f.format_struct_literal(ty, fields));
            }
            Expr::StructLiteral { ty, fields, .. } => self.format_struct_literal(ty, fields),
            Expr::Borrow { mutable, expr, .. } => self.format_borrow(*mutable, expr),
        }
    }

    fn format_if(&mut self, condition: &Expr, then_branch: &Block, else_branch: Option<&Expr>) {
        self.write("if ");
        self.format_header(condition);
        self.write(" ");
        self.format_block(then_branch);
        if let Some(else_br) = else_branch {
            self.write(" else ");
            self.format_expr(else_br);
        }
    }

    fn format_match(&mut self, scrutinee: &Expr, arms: &[MatchArm]) {
        self.write("match ");
        self.format_header(scrutinee);
        self.bracketed(" {", "}", |f| {
            f.newline();
            f.indent();
            for arm in arms {
                f.write_indent();
                f.format_arm(arm);
                if !matches!(arm.body, Expr::Block(_)) {
                    f.write(",");
                }
                f.newline();
            }
            f.dedent();
            f.write_indent();
        });
    }

    /// One arm without its separator; a spliced list of arms is its `#(..)`.
    fn format_arm(&mut self, arm: &MatchArm) {
        self.format_pat(&arm.pattern);
        if matches!(&arm.body, Expr::Ident(name, _) if name == SPLICED_LIST) {
            return;
        }
        if let Some(guard) = &arm.guard {
            self.write(" if ");
            self.format_expr(guard);
        }
        self.write(" => ");
        self.format_arm_body(&arm.body);
    }

    /// An arm that starts with a block ends with it, so `(if a { 1 } else { 2 }) + 3`
    /// is written inside parentheses.
    fn format_arm_body(&mut self, body: &Expr) {
        if continues_block(body) {
            self.bracketed("(", ")", |f| f.format_expr(body));
        } else {
            self.format_expr(body);
        }
    }

    fn format_call(&mut self, callee: &Expr, type_args: &[Ty], args: &[Expr]) {
        self.format_expr_with_precedence(callee, 12);
        if matches!(callee, Expr::Ident(name, _) if name == OFFSET_OF)
            && let [Expr::Literal(Literal::String(field), span)] = args
            && !self.source_text(*span).starts_with('"')
        {
            self.format_call_arguments(type_args, &[Expr::Ident(field.clone(), *span)]);
            return;
        }
        self.format_call_arguments(type_args, args);
    }

    /// `<A, B>(x, y)`.
    fn format_call_arguments(&mut self, type_args: &[Ty], args: &[Expr]) {
        if !type_args.is_empty() {
            self.write("<");
            for (i, ty) in type_args.iter().enumerate() {
                if i > 0 {
                    self.write(", ");
                }
                self.format_ty(ty);
            }
            self.write(">");
        }
        self.bracketed("(", ")", |f| f.format_list(args));
    }

    fn format_associated_call(&mut self, ty: &Ty, function: &str, args: &[Expr], called: bool) {
        self.format_ty(ty);
        self.write("::");
        if function == SPLICED_NAME
            && let [name, rest @ ..] = args
        {
            self.format_expr(name);
            if called {
                self.bracketed("(", ")", |f| f.format_list(rest));
            }
            return;
        }
        self.write(function);
        if !args.is_empty() {
            self.bracketed("(", ")", |f| f.format_list(args));
        } else {
            if called {
                self.write("()");
            }
        }
    }

    fn format_binary(&mut self, op: &BinaryOp, left: &Expr, right: &Expr) {
        let prec = binary_precedence(op);
        self.format_expr_with_precedence(left, prec);
        self.write(" ");
        self.write(bin_op_str(op));
        self.write(" ");
        self.format_expr_with_precedence(right, prec + 1);
    }

    fn format_index(&mut self, base: &Expr, index: &[Expr]) {
        self.format_expr_with_precedence(base, 12);
        self.bracketed("[", "]", |f| f.format_list(index));
    }

    fn format_return(&mut self, val: Option<&Expr>) {
        self.write("return");
        if let Some(v) = val {
            self.write(" ");
            self.format_expr(v);
        }
    }

    fn format_break(&mut self, val: Option<&Expr>) {
        self.write("break");
        if let Some(v) = val {
            self.write(" ");
            self.format_expr(v);
        }
    }

    fn format_closure(&mut self, is_move: bool, params: &[ClosureParam], body: &Expr) {
        if is_move {
            self.write("move ");
        }
        self.write("|");
        for (index, param) in params.iter().enumerate() {
            if index > 0 {
                self.write(", ");
            }
            self.format_pat(&param.pattern);
            if let Some(ty) = &param.ty {
                self.write(": ");
                self.format_ty(ty);
            }
        }
        self.write("| ");
        self.format_expr(body);
    }

    fn format_select(&mut self, arms: &[SelectArm], default: Option<&Block>) {
        self.bracketed("select {", "}", |f| {
            f.newline();
            f.indent();
            for arm in arms {
                f.write_indent();
                if let Some(binding) = &arm.binding {
                    f.format_pat(binding);
                    f.write(" = ");
                }
                f.format_expr(&arm.operation);
                f.format_select_body(&arm.body);
            }
            if let Some(def) = default {
                f.write_indent();
                f.write("default");
                f.format_select_body(def);
            }
            f.dedent();
            f.write_indent();
        });
    }

    /// The parser keeps an arm's body as the tail of a block of its own.
    fn format_select_body(&mut self, body: &Block) {
        self.write(" => ");
        match body.tail.as_deref() {
            Some(tail) if body.stmts.is_empty() => {
                self.format_arm_body(tail);
                if !matches!(tail, Expr::Block(_)) {
                    self.write(",");
                }
            }
            _ => self.format_block(body),
        }
        self.newline();
    }

    fn format_quote(&mut self, body: &QuoteBody) {
        self.bracketed("quote {", "}", |f| f.format_quote_body(body));
    }

    fn format_quote_body(&mut self, body: &QuoteBody) {
        match body {
            QuoteBody::Item(item) => self.format_item(item),
            QuoteBody::Expr(expr) => self.format_expr(expr),
            QuoteBody::Arm(arm) => self.format_arm(arm),
            QuoteBody::Field(name, value) => self.format_field(name, value),
        }
    }

    fn format_struct_literal(&mut self, ty: &Ty, fields: &[(String, Expr)]) {
        self.format_ty(ty);
        let fields = match fields {
            [(marker, name), rest @ ..] if marker == SPLICED_VARIANT => {
                self.write("::");
                match name {
                    Expr::Literal(Literal::String(name), _) => self.write(name),
                    splice => self.format_expr(splice),
                }
                rest
            }
            _ => fields,
        };
        self.write(" {");
        if fields.is_empty() {
            self.write("}");
        } else {
            self.write(" ");
            for (i, (name, val)) in fields.iter().enumerate() {
                if i > 0 {
                    self.write(", ");
                }
                match val {
                    Expr::Ident(value, _) if value == name => self.write(name),
                    _ => self.format_field(name, val),
                }
            }
            self.write(" }");
        }
    }

    /// `name: value`, or a quote template's `#(name): value` or `#(fields)`.
    /// Never the shorthand: `quote { w }` would parse back as an expression.
    fn format_field(&mut self, name: &str, value: &Expr) {
        match (name, value) {
            (SPLICED_LIST, splice) => self.format_expr(splice),
            (SPLICED_NAME, Expr::Tuple(parts, _)) if parts.len() == 2 => {
                self.format_expr(&parts[0]);
                self.write(": ");
                self.format_expr(&parts[1]);
            }
            _ => {
                self.write(name);
                self.write(": ");
                self.format_expr(value);
            }
        }
    }

    fn format_borrow(&mut self, mutable: bool, expr: &Expr) {
        self.write("&");
        if mutable {
            self.write("mut ");
        }
        self.format_expr_with_precedence(expr, 11);
    }
}

/// Whether `expr` starts with a block and goes on after it with more than a `.` or a `?`.
fn continues_block(expr: &Expr) -> bool {
    match expr {
        Expr::Binary { left: first, .. } | Expr::Cast { expr: first, .. } => starts_with_block(first),
        Expr::Index { base: first, .. } | Expr::Call { callee: first, .. } => {
            is_block_like(first) || continues_block(first)
        }
        Expr::MethodCall { receiver: first, .. } | Expr::Field { base: first, .. } | Expr::Try { expr: first, .. } => {
            continues_block(first)
        }
        _ => false,
    }
}

fn starts_with_block(expr: &Expr) -> bool {
    match expr {
        Expr::Binary { left: first, .. }
        | Expr::Cast { expr: first, .. }
        | Expr::Index { base: first, .. }
        | Expr::Call { callee: first, .. }
        | Expr::MethodCall { receiver: first, .. }
        | Expr::Field { base: first, .. }
        | Expr::Try { expr: first, .. } => starts_with_block(first),
        _ => is_block_like(expr),
    }
}

fn expr_precedence(expr: &Expr) -> u8 {
    match expr {
        Expr::Assign { .. } => 1,
        Expr::Binary { op, .. } => binary_precedence(op),
        Expr::Unary { .. } | Expr::Borrow { .. } => 11,
        Expr::Cast { .. } => 10,
        _ => 12,
    }
}

fn binary_precedence(op: &BinaryOp) -> u8 {
    match op {
        BinaryOp::Or => 2,
        BinaryOp::And => 3,
        BinaryOp::Eq | BinaryOp::Ne | BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => 4,
        BinaryOp::BitOr => 5,
        BinaryOp::BitXor => 6,
        BinaryOp::BitAnd => 7,
        BinaryOp::Shl | BinaryOp::Shr => 8,
        BinaryOp::Add | BinaryOp::Sub => 9,
        BinaryOp::Mul | BinaryOp::Div | BinaryOp::Rem => 10,
    }
}

fn bin_op_str(op: &BinaryOp) -> &'static str {
    match op {
        BinaryOp::Add => "+",
        BinaryOp::Sub => "-",
        BinaryOp::Mul => "*",
        BinaryOp::Div => "/",
        BinaryOp::Rem => "%",
        BinaryOp::Eq => "==",
        BinaryOp::Ne => "!=",
        BinaryOp::Lt => "<",
        BinaryOp::Le => "<=",
        BinaryOp::Gt => ">",
        BinaryOp::Ge => ">=",
        BinaryOp::And => "&&",
        BinaryOp::Or => "||",
        BinaryOp::BitAnd => "&",
        BinaryOp::BitOr => "|",
        BinaryOp::BitXor => "^",
        BinaryOp::Shl => "<<",
        BinaryOp::Shr => ">>",
    }
}

fn unary_op_str(op: &UnaryOp) -> &'static str {
    match op {
        UnaryOp::Not => "!",
        UnaryOp::Neg => "-",
        UnaryOp::Deref => "*",
        UnaryOp::BitNot => "~",
    }
}
