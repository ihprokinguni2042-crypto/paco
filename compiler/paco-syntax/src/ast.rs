//! Abstract syntax tree definitions and visitor infrastructure.

use paco_span::{Node, NodeId, Span};

/// The method a desugared `for x in e` calls on `e` for its iterator: later
/// passes read `e.$iter()` as `e` itself when `e`'s type has `next`, else as
/// `e.iter()` for a `&C`, `e.iter_mut()` for a `&mut C` and `e.into_iter()`
/// for a `C` (`paco_types::for_iter_method`). The `$` keeps it out of reach
/// of source code.
pub const FOR_ITER_METHOD: &str = "$iter";

/// The method that `value(args)` calls when `value` is not a function.
pub const CALL_METHOD: &str = "call";

/// The prelude types `a..b` and `a..=b` build, through their `new`.
pub const RANGE_TYPE: &str = "Range";
pub const RANGE_INCLUSIVE_TYPE: &str = "RangeInclusive";

/// Begins the name of the iterator that a `for` loop steps through.
pub const FOR_CURSOR_PREFIX: &str = "$paco_for_iter_";

#[derive(Clone, Debug, PartialEq)]
pub struct Module {
    pub name: Option<ModuleDecl>,
    pub items: Vec<Item>,
    pub span: Span,
}

/// The name in front of a call's argument `index`, as in `f(capacity: 8)`.
#[derive(Clone, Debug, PartialEq)]
pub struct ArgName {
    pub index: usize,
    pub name: String,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ModuleDecl {
    pub name: String,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Item {
    Fn(FnDecl),
    Struct(StructDecl),
    Enum(EnumDecl),
    Trait(TraitDecl),
    Methods(MethodsBlock),
    Use(UseDecl),
    Const(ConstDecl),
    Extern(ExternBlock),
}

/// The body of a `quote { .. }` expression (`Expr::Quote`,
/// `phase-9-comptime` Decision 7): the template parses as an item when
/// its content starts with an item keyword (e.g. `methods`), as a match
/// arm when it holds a top-level `=>`, as a struct-literal field when it
/// starts with `name:` or `#(name):`, and as an expression otherwise. An
/// arm or a field is only ever spliced into a list (`match e { #(arms) }`,
/// `T { #(fields) }`).
#[derive(Clone, Debug, PartialEq)]
pub enum QuoteBody {
    Item(Item),
    Expr(Expr),
    Arm(MatchArm),
    /// One struct-literal field, in `Expr::StructLiteral`'s own form.
    Field(String, Expr),
}

/// Inside a `quote` template, a name that is spliced rather than written.
/// A struct-literal field named this holds `(#(name), value)` as an
/// `Expr::Tuple`; an `Expr::AssociatedCall` whose `function` is this takes
/// its name from `args[0]`'s splice (`T::#(name)(..)`). No source
/// identifier can contain `#`, so the marker never collides with a name.
pub const SPLICED_NAME: &str = "#";

/// Inside a `quote` template, a splice of a list of `Code`: a
/// struct-literal field named this, whose value is the `Expr::Splice`
/// (`T { #(fields) }`), and a match arm whose body is `Expr::Ident` of
/// this, whose pattern is the `Pat::Splice` (`match e { #(arms) }`).
pub const SPLICED_LIST: &str = "#..";

/// Inside a `quote` template, the first field of a struct literal that builds a
/// variant of a spliced type (`#(t)::Rect { .. }`, `#(t)::#(name) { .. }`). Its
/// value is the variant's name: a string literal, or the `Expr::Splice`.
pub const SPLICED_VARIANT: &str = "#::";

/// `#[derive(Display, Serialize)]` (grammar.ebnf's `OuterAttribute`).
/// `name` is the bare identifier (`derive`); `args` is empty for a
/// bare `#[name]` with no parenthesized argument list at all (`()` with
/// zero args, e.g. `#[test]`, parses to `Some(vec![])` — distinct from no
/// parens — but this AST collapses both to an empty `args`, since no
/// current consumer needs to tell them apart).
#[derive(Clone, Debug, PartialEq)]
pub struct Attribute {
    pub name: String,
    pub args: Vec<AttributeArg>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum AttributeArg {
    Literal(Literal, Span),
    Path(Vec<String>, Span),
    Nested(Attribute),
    /// `key = path`, as in `#[derivative(of = f)]`.
    Assign(String, Vec<String>, Span),
    /// `key = literal`, as in `#[link(name = "m")]`.
    AssignLiteral(String, Literal, Span),
    /// `name(args)`, as in `#[repr(align(64))]`.
    Call(String, Vec<AttributeArg>, Span),
}

#[derive(Clone, Debug, PartialEq)]
pub struct ExternBlock {
    pub abi: String,
    pub functions: Vec<FnSignature>,
    pub attrs: Vec<Attribute>,
    pub span: Span,
}

/// `const NAME: Type = Expr` (RFC 0008, constants). `ty` is mandatory — unlike
/// `LetStmt.ty`, a `const`'s type is never inferred.
#[derive(Clone, Debug, PartialEq)]
pub struct ConstDecl {
    pub name: String,
    pub ty: Ty,
    pub value: Expr,
    pub is_pub: bool,
    pub attrs: Vec<Attribute>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct FnDecl {
    pub name: String,
    pub name_splice: Option<Box<Expr>>,
    pub generics: Vec<GenericParam>,
    pub params: Vec<Param>,
    pub return_ty: Option<Ty>,
    pub body: Block,
    pub is_pub: bool,
    pub is_unsafe: bool,
    pub is_iter: bool,
    pub is_comptime: bool,
    pub extern_abi: Option<String>,
    pub attrs: Vec<Attribute>,
    /// Its body is a [`TokenKind::Body`](crate::lex::TokenKind::Body), and
    /// `{ loop {} }` here: the last check had nothing against the function and
    /// nothing around it changed, so there is nothing to check.
    pub is_unread: bool,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct GenericParam {
    pub name: String,
    pub kind: GenericParamKind,
    pub bounds: Vec<Ty>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum GenericParamKind {
    Type,
    Lifetime,
    Const(Ty),
    ConstPack(Ty),
    Dim,
    /// `where T::Item: Ord`: no parameter, only the bounds of a projection,
    /// whose `name` is `T::Item`.
    Projection,
}

impl GenericParam {
    /// Whether a use of the item gives it an argument.
    pub fn takes_argument(&self) -> bool {
        !matches!(self.kind, GenericParamKind::Lifetime | GenericParamKind::Projection)
    }

    pub fn is_const(&self) -> bool {
        matches!(self.kind, GenericParamKind::Const(_) | GenericParamKind::ConstPack(_))
    }

    pub fn is_pack(&self) -> bool {
        matches!(self.kind, GenericParamKind::ConstPack(_))
    }

    pub fn is_dim(&self) -> bool {
        matches!(self.kind, GenericParamKind::Dim)
    }
}

impl PartialEq<String> for GenericParam {
    fn eq(&self, other: &String) -> bool {
        self.kind == GenericParamKind::Type && &self.name == other
    }
}

impl PartialEq<&str> for GenericParam {
    fn eq(&self, other: &&str) -> bool {
        self.kind == GenericParamKind::Type && self.name == *other
    }
}

/// The prelude function whose argument is the bare name of a field.
pub const OFFSET_OF: &str = "offset_of";

pub fn has_derive(attrs: &[Attribute], name: &str) -> bool {
    attrs
        .iter()
        .filter(|attr| attr.name == "derive")
        .flat_map(|attr| &attr.args)
        .any(|arg| matches!(arg, AttributeArg::Path(path, _) if path.last().is_some_and(|last| last == name)))
}

/// The names of the parameters in `params` bounded by the trait `bound`.
pub fn bounded_by(params: &[GenericParam], bound: &str) -> Vec<String> {
    params
        .iter()
        .filter(|param| {
            param.bounds.iter().any(|ty| matches!(ty, Ty::Path(path, _) | Ty::Generic { path, .. } if path.last().is_some_and(|last| last == bound)))
        })
        .map(|param| param.name.clone())
        .collect()
}

/// The bounds that make a type parameter `Copy`: `Copy` itself, and the traits
/// only numeric primitives satisfy.
pub const COPY_BOUNDS: [&str; 3] = ["Copy", "Numeric", "Float"];

/// The type parameters whose values copy.
pub fn copy_bounded(params: &[GenericParam]) -> Vec<String> {
    COPY_BOUNDS.iter().flat_map(|bound| bounded_by(params, bound)).collect()
}

/// The traits `param` is bounded by, by plain name.
pub fn bound_names(param: &GenericParam) -> Vec<String> {
    param
        .bounds
        .iter()
        .filter_map(|bound| match bound {
            Ty::Path(path, _) | Ty::Generic { path, .. } => path.last().cloned(),
            _ => None,
        })
        .collect()
}

pub fn generic_names(params: &[GenericParam]) -> Vec<String> {
    params.iter().filter(|param| param.takes_argument()).map(|param| param.name.clone()).collect()
}

#[derive(Clone, Debug, PartialEq)]
pub struct Param {
    pub pattern: Pat,
    pub ty: Ty,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct StructDecl {
    pub name: String,
    pub generics: Vec<GenericParam>,
    pub fields: Vec<FieldDecl>,
    pub methods: Vec<FnDecl>,
    pub consts: Vec<ConstDecl>,
    /// `type Name = Ty;` members, e.g. `Differentiable`'s `Tangent`.
    pub assoc_types: Vec<AssocTypeDecl>,
    pub is_pub: bool,
    /// Declared with `union`: every field is at offset 0.
    pub is_union: bool,
    pub attrs: Vec<Attribute>,
    pub span: Span,
}

impl StructDecl {
    /// Whether a value is duplicated by copying its bytes.
    pub fn is_copy(&self) -> bool {
        self.is_union || has_derive(&self.attrs, "Copy")
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct FieldDecl {
    pub name: String,
    pub ty: Ty,
    pub is_pub: bool,
    pub attrs: Vec<Attribute>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct EnumDecl {
    pub name: String,
    pub generics: Vec<GenericParam>,
    pub variants: Vec<EnumVariant>,
    pub methods: Vec<FnDecl>,
    pub consts: Vec<ConstDecl>,
    pub assoc_types: Vec<AssocTypeDecl>,
    pub is_pub: bool,
    pub attrs: Vec<Attribute>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct EnumVariant {
    pub name: String,
    pub fields: VariantFields,
    /// `Red = 4`: the value C sees, on an enum with a `#[repr]`.
    pub discriminant: Option<Expr>,
    pub attrs: Vec<Attribute>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum VariantFields {
    Unit,
    Tuple(Vec<Ty>),
    Struct(Vec<FieldDecl>),
}

impl Ty {
    /// This named type under another path, keeping its arguments; any other type
    /// as it is.
    pub fn with_path(&self, path: Vec<String>) -> Ty {
        match self {
            Self::Path(_, span) => Self::Path(path, *span),
            Self::Generic { args, span, .. } => Self::Generic { path, args: args.clone(), span: *span },
            other => other.clone(),
        }
    }
}

impl VariantFields {
    /// The payload's types in declaration order, named or not.
    pub fn types(&self) -> Vec<&Ty> {
        match self {
            Self::Unit => Vec::new(),
            Self::Tuple(types) => types.iter().collect(),
            Self::Struct(fields) => fields.iter().map(|field| &field.ty).collect(),
        }
    }

    /// The payload's field names in declaration order; empty unless the
    /// variant names them.
    pub fn names(&self) -> Vec<&str> {
        match self {
            Self::Unit | Self::Tuple(_) => Vec::new(),
            Self::Struct(fields) => fields.iter().map(|field| field.name.as_str()).collect(),
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct TraitDecl {
    pub name: String,
    pub generics: Vec<GenericParam>,
    pub methods: Vec<FnSignature>,
    pub consts: Vec<ConstDecl>,
    pub assoc_types: Vec<AssocTypeDecl>,
    pub is_pub: bool,
    pub attrs: Vec<Attribute>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct FnSignature {
    pub name: String,
    pub generics: Vec<GenericParam>,
    pub params: Vec<Param>,
    pub return_ty: Option<Ty>,
    pub body: Option<Block>,
    pub attrs: Vec<Attribute>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct AssocTypeDecl {
    pub name: String,
    /// `type Item: Eq + Hash;`, only in a trait.
    pub bounds: Vec<Ty>,
    pub default: Option<Ty>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct MethodsBlock {
    pub generics: Vec<GenericParam>,
    pub target: Ty,
    /// The trait of a qualified block, `methods T: Trait<Args> { .. }`. Its
    /// methods are named by `qualified_method_name`, so two blocks that both
    /// define `from` never collide.
    pub trait_ref: Option<Ty>,
    pub methods: Vec<FnDecl>,
    pub consts: Vec<ConstDecl>,
    /// `type Name = Ty;` members, which only a qualified block may have.
    pub assoc_types: Vec<AssocTypeDecl>,
    pub attrs: Vec<Attribute>,
    pub span: Span,
}

impl MethodsBlock {
    /// Whether the block takes a dimension that its type has only inside an
    /// argument: `N` in `methods<dim N> Holder<(Cells<N>, f32)>`. The arguments
    /// of the type then don't say that there is a value to pass, so an instance
    /// of a method is keyed by the block's own parameters.
    pub fn has_inner_dimension(&self) -> bool {
        fn names<'t>(ty: &'t Ty, found: &mut Vec<&'t str>) {
            match ty {
                Ty::Path(path, _) => found.extend(path.first().map(String::as_str)),
                Ty::Expand(name, _) => found.push(name),
                Ty::Generic { args, .. } | Ty::Tuple(args, _) | Ty::Array(args, _) => {
                    args.iter().for_each(|arg| names(arg, found));
                }
                Ty::Slice(ty, _) | Ty::Borrow { ty, .. } | Ty::RawPointer { ty, .. } => names(ty, found),
                Ty::Fn { params, return_ty, .. } => {
                    params.iter().chain(return_ty.as_deref()).for_each(|ty| names(ty, found));
                }
                _ => {}
            }
        }
        let args = match &self.target {
            Ty::Generic { args, .. } | Ty::Array(args, _) => &args[..],
            Ty::Slice(element, _) => std::slice::from_ref(&**element),
            _ => &[],
        };
        let (own, inner): (Vec<&Ty>, Vec<&Ty>) =
            args.iter().partition(|arg| matches!(arg, Ty::Path(..) | Ty::Expand(..) | Ty::Const(..)));
        let (mut direct, mut inside) = (Vec::new(), Vec::new());
        own.into_iter().for_each(|arg| names(arg, &mut direct));
        inner.into_iter().for_each(|arg| names(arg, &mut inside));
        self.generics.iter().filter(|param| param.is_dim() || param.is_const()).any(|param| {
            let name = param.name.as_str();
            inside.contains(&name) && !direct.contains(&name)
        })
    }

    /// Names each method after the block's trait. Run once the target and the
    /// trait hold no splice; running it again changes nothing.
    pub fn qualify_methods(&mut self) {
        let Some(trait_ref) = &self.trait_ref else { return };
        let mut qualifier = crate::fmt::format_ty(trait_ref);
        // Blocks for `Box<i64>` and `Box<string>` are told apart by the
        // target; `Box<T>` is every `Box`, and needs no mention.
        let covers_every_instance = match &self.target {
            Ty::Generic { args, .. } => {
                let mut seen = Vec::new();
                args.iter().all(|arg| match arg {
                    Ty::Path(path, _) if path.len() == 1 && self.generics.iter().any(|param| param.name == path[0]) => {
                        let fresh = !seen.contains(&&path[0]);
                        seen.push(&path[0]);
                        fresh
                    }
                    Ty::Expand(..) => true,
                    _ => false,
                })
            }
            _ => true,
        };
        if !covers_every_instance {
            qualifier = format!("{qualifier} for {}", crate::fmt::format_ty(&self.target));
        }
        // Dropping a value looks its destructor up by the type alone, so it
        // keeps the plain name whichever block declares it.
        if qualifier == "Drop" {
            return;
        }
        for method in &mut self.methods {
            method.name = qualified_method_name(&qualifier, base_method_name(&method.name));
        }
    }
}

/// `<From<IoError>>::from`: the name of a method of a qualified block.
pub fn qualified_method_name(qualifier: &str, method: &str) -> String {
    format!("<{qualifier}>::{method}")
}

/// The name a method is written with, without the trait of its block.
pub fn base_method_name(name: &str) -> &str {
    match name.rfind(">::") {
        Some(end) if name.starts_with('<') => &name[end + 3..],
        _ => name,
    }
}

/// The type and the method of a method's symbol, `Type::method` or
/// `Type::<Trait<Args>>::method`.
pub fn split_method_symbol(symbol: &str) -> Option<(&str, &str)> {
    symbol.split_once("::<").map(|(ty, _)| (ty, &symbol[ty.len() + 2..])).or_else(|| symbol.rsplit_once("::"))
}

/// Which grammar form (RFC 0012, modules and visibility) a `UseDecl.path` was parsed from: plain
/// `::`-separated (`use a::b::c`) or `DomainPath` (`use a.b/c`). Both
/// flatten to the same `Vec<String>`, so this is the only way downstream
/// code (e.g. `git-module-fetch`'s dependency resolution) can tell them
/// apart once parsing is done.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UsePathKind {
    Plain,
    Domain,
}

#[derive(Clone, Debug, PartialEq)]
pub struct UseDecl {
    pub path: Vec<String>,
    pub alias: Option<String>,
    pub kind: UsePathKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub tail: Option<Box<Expr>>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Stmt {
    Let(LetStmt),
    Expr(Expr),
    Item(Item),
}

#[derive(Clone, Debug, PartialEq)]
pub struct LetStmt {
    pub mutable: bool,
    pub pattern: Pat,
    pub ty: Option<Ty>,
    /// `None` only after a reported error.
    pub value: Option<Expr>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Expr {
    Literal(Literal, Span),
    Ident(String, Span),
    Block(Box<Block>),
    Unsafe(Box<Block>, Span),
    If {
        condition: Box<Expr>,
        then_branch: Block,
        else_branch: Option<Box<Expr>>,
        span: Span,
    },
    Loop {
        body: Block,
        span: Span,
    },
    While {
        condition: Box<Expr>,
        body: Block,
        span: Span,
    },
    Match {
        scrutinee: Box<Expr>,
        arms: Vec<MatchArm>,
        span: Span,
    },
    Call {
        callee: Box<Expr>,
        type_args: Vec<Ty>,
        args: Vec<Expr>,
        names: Vec<ArgName>,
        span: Span,
    },
    MethodCall {
        receiver: Box<Expr>,
        method: String,
        /// Where `method` is written.
        name_span: Span,
        type_args: Vec<Ty>,
        args: Vec<Expr>,
        names: Vec<ArgName>,
        span: Span,
    },
    /// `T::name(args)`, or the path `T::name` when `called` is false: a unit
    /// variant or a constant.
    AssociatedCall {
        ty: Ty,
        function: String,
        /// Where `function` is written.
        name_span: Span,
        args: Vec<Expr>,
        names: Vec<ArgName>,
        called: bool,
        span: Span,
    },
    Binary {
        op: BinaryOp,
        left: Box<Expr>,
        right: Box<Expr>,
        span: Span,
    },
    Unary {
        op: UnaryOp,
        expr: Box<Expr>,
        span: Span,
    },
    /// `target = value`, or with `op` the compound `target op= rhs`. A
    /// compound assignment keeps `value` as `target op rhs`, whose `left` is
    /// a copy of `target` that stands for the place's current value: the
    /// place is evaluated once, then read, then written.
    Assign {
        target: Box<Expr>,
        value: Box<Expr>,
        op: Option<BinaryOp>,
        span: Span,
    },
    Field {
        base: Box<Expr>,
        field: String,
        span: Span,
    },
    Index {
        base: Box<Expr>,
        index: Vec<Expr>,
        span: Span,
    },
    Try {
        expr: Box<Expr>,
        span: Span,
    },
    Cast {
        expr: Box<Expr>,
        ty: Ty,
        span: Span,
    },
    Return(Option<Box<Expr>>, Span),
    Break(Option<Box<Expr>>, Span),
    Continue(Span),
    Spawn {
        expr: Box<Expr>,
        span: Span,
    },
    Closure {
        /// `move |..| ..`: captures by value instead of by borrow.
        is_move: bool,
        params: Vec<ClosureParam>,
        body: Box<Expr>,
        span: Span,
    },
    Select {
        arms: Vec<SelectArm>,
        default: Option<Block>,
        span: Span,
    },
    Comptime {
        expr: Box<Expr>,
        span: Span,
    },
    /// `quote { .. }` (`phase-9-comptime` Decision 7): a comptime-only
    /// template, parsed with the ordinary `Item`/`Expr` grammar except
    /// for `#(expr)` splice points (`Expr::Splice`/`Ty::Splice`) — one
    /// item (e.g. a `methods` block) or one expression, decided by
    /// whichever the template's own body parses as. Evaluating it walks
    /// the template, evaluates each splice, and produces a `Code` value.
    Quote(Box<QuoteBody>, Span),
    /// `#(expr)` outside a type position — an expression-position splice
    /// point, only meaningful inside a `quote { .. }` template. `expr` is
    /// evaluated when the enclosing template is spliced, and its value
    /// becomes a literal (or, if it is itself a `Code`, that `Code`'s own
    /// AST is embedded directly).
    Splice(Box<Expr>, Span),
    Yield(Box<Expr>, Span),
    StructLiteral {
        ty: Ty,
        fields: Vec<(String, Expr)>,
        span: Span,
    },
    Borrow {
        mutable: bool,
        expr: Box<Expr>,
        span: Span,
    },
    /// `(a, b)`; `()` is the unit value.
    Tuple(Vec<Expr>, Span),
    /// `[a, b, c]`
    Array(Vec<Expr>, Span),
    /// `[value; len]`, whose length is written like that of a `[T; N]`.
    ArrayRepeat {
        value: Box<Expr>,
        len: Box<Ty>,
        span: Span,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub struct MatchArm {
    pub pattern: Pat,
    pub guard: Option<Expr>,
    pub body: Expr,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ClosureParam {
    pub pattern: Pat,
    pub ty: Option<Ty>,
    pub span: Span,
}

/// `binding = operation => body`, one arm of a `select`.
#[derive(Clone, Debug, PartialEq)]
pub struct SelectArm {
    /// A name or `_`; `None` when the arm has no `=`.
    pub binding: Option<Pat>,
    pub operation: Expr,
    pub body: Block,
    pub span: Span,
}

/// What a `select` arm waits for.
#[derive(Clone, Copy, Debug)]
pub enum SelectOperation<'a> {
    Recv {
        receiver: &'a Expr,
    },
    Send {
        sender: &'a Expr,
        value: &'a Expr,
    },
    /// `timeout(limit)`, which is part of the `select` syntax and not a call.
    Timeout {
        limit: &'a Expr,
    },
}

impl SelectArm {
    /// `None` when the operation has none of the three forms.
    pub fn waits_for(&self) -> Option<SelectOperation<'_>> {
        match &self.operation {
            Expr::MethodCall { receiver, method, args, .. } => match (method.as_str(), args.as_slice()) {
                ("recv", []) => Some(SelectOperation::Recv { receiver }),
                ("send", [value]) => Some(SelectOperation::Send { sender: receiver, value }),
                _ => None,
            },
            Expr::Call { callee, args, .. } if self.binding.is_none() => match (callee.as_ref(), args.as_slice()) {
                (Expr::Ident(name, _), [limit]) if name == "timeout" => Some(SelectOperation::Timeout { limit }),
                _ => None,
            },
            _ => None,
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Literal {
    /// Wide enough for every `u64` and for the magnitude of `i64::MIN`; the
    /// type checker decides whether the value fits the type it gets.
    Int(i128),
    Float(f64),
    Bool(bool),
    String(String),
    Char(char),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BinaryOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnaryOp {
    Not,
    Neg,
    Deref,
    BitNot,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Pat {
    Ident(String, Span),
    Wildcard(Span),
    Literal(Literal, Span),
    Tuple(Vec<Pat>, Span),
    Struct {
        path: Vec<String>,
        fields: Vec<(String, Pat)>,
        rest: bool,
        span: Span,
    },
    Enum {
        path: Vec<String>,
        fields: Vec<Pat>,
        span: Span,
    },
    Range {
        start: Box<Pat>,
        end: Box<Pat>,
        inclusive: bool,
        span: Span,
    },
    Or(Vec<Pat>, Span),
    Binding {
        name: String,
        pattern: Box<Pat>,
        span: Span,
    },
    Reference {
        mutable: bool,
        pattern: Box<Pat>,
        span: Span,
    },
    /// `#(p)` in a `quote` template's pattern: the boxed expression is the
    /// `Expr::Splice` itself, so a visitor reaches it like any other splice
    /// (`walk_arm`). Substitution replaces it before anything else reads
    /// the pattern.
    Splice(Box<Expr>, Span),
}

macro_rules! nodes {
    ($($node:ty => $span:expr),+ $(,)?) => {
        $(impl Node for $node {
            fn node(&self) -> Option<NodeId> {
                ($span)(self).node()
            }
        })+
    };
}

// A block has the same number as a body and as an expression.
nodes! {
    Expr => crate::parse::expr_span,
    Pat => crate::parse::pat_span,
    Ty => crate::parse::ty_span,
    Block => |block: &Block| block.span,
    LetStmt => |statement: &LetStmt| statement.span,
    Param => |param: &Param| param.span,
    FnDecl => |function: &FnDecl| function.span,
    StructDecl => |decl: &StructDecl| decl.span,
    EnumDecl => |decl: &EnumDecl| decl.span,
    MethodsBlock => |block: &MethodsBlock| block.span,
}

/// The `Expr::Splice` nodes in `pattern`, outermost first.
pub fn pat_splices(pattern: &Pat) -> Vec<&Expr> {
    let mut found = Vec::new();
    let mut pending = vec![pattern];
    while let Some(pattern) = pending.pop() {
        match pattern {
            Pat::Splice(splice, _) => found.push(splice.as_ref()),
            Pat::Tuple(items, _) | Pat::Enum { fields: items, .. } | Pat::Or(items, _) => {
                pending.extend(items.iter().rev());
            }
            Pat::Struct { fields, .. } => pending.extend(fields.iter().rev().map(|(_, pattern)| pattern)),
            Pat::Range { start, end, .. } => pending.extend([end.as_ref(), start.as_ref()]),
            Pat::Binding { pattern, .. } | Pat::Reference { pattern, .. } => pending.push(pattern),
            Pat::Ident(..) | Pat::Wildcard(_) | Pat::Literal(..) => {}
        }
    }
    found
}

/// A `quote` template's body: its item, its expression, its field's value,
/// or its arm.
pub fn walk_quote_body<V: Visit + ?Sized>(visitor: &mut V, body: &QuoteBody) {
    match body {
        QuoteBody::Item(item) => visitor.visit_item(item),
        QuoteBody::Expr(expr) | QuoteBody::Field(_, expr) => visitor.visit_expr(expr),
        QuoteBody::Arm(arm) => walk_arm(visitor, arm),
    }
}

/// A match arm's splices, then its guard and its body.
pub fn walk_arm<V: Visit + ?Sized>(visitor: &mut V, arm: &MatchArm) {
    for splice in pat_splices(&arm.pattern) {
        visitor.visit_expr(splice);
    }
    if let Some(guard) = &arm.guard {
        visitor.visit_expr(guard);
    }
    visitor.visit_expr(&arm.body);
}

#[derive(Clone, Debug, PartialEq)]
pub enum Ty {
    Path(Vec<String>, Span),
    Generic {
        path: Vec<String>,
        args: Vec<Ty>,
        span: Span,
    },
    Tuple(Vec<Ty>, Span),
    Slice(Box<Ty>, Span),
    /// `[T; N]`: the element type, then the length as a const generic argument.
    Array(Vec<Ty>, Span),
    Borrow {
        mutable: bool,
        lifetime: Option<String>,
        ty: Box<Ty>,
        span: Span,
    },
    RawPointer {
        mutable: bool,
        ty: Box<Ty>,
        span: Span,
    },
    Dyn {
        trait_path: Vec<String>,
        args: Vec<Ty>,
        span: Span,
    },
    Fn {
        params: Vec<Ty>,
        return_ty: Option<Box<Ty>>,
        /// `Some("C")` for `extern "C" fn(..)`; `None` for a plain `fn(..)`
        /// higher-order-parameter type.
        extern_abi: Option<String>,
        /// `unsafe extern "C" fn(..)`, as a foreign function coerces to.
        is_unsafe: bool,
        /// `move fn(..)`: the type of a closure that owns its captures.
        is_move: bool,
        span: Span,
    },
    Infer(Span),
    Never(Span),
    Const(Box<Expr>, Span),
    DynDim(Span),
    Expand(String, Span),
    /// `Item = T`, only as an argument of a bound: the bound's associated
    /// type `Item` must be `T`.
    AssocBinding(String, Box<Ty>, Span),
    /// `?b`: a dimension chosen by the producer, opened by the consumer.
    Existential(String, Span),
    /// `#(expr)` in a type position, only meaningful inside a `quote { ..
    /// }` template (`phase-9-comptime` Decision 7) — `expr` is evaluated
    /// (to a `Value::Type`) when the template is spliced, becoming a
    /// `Ty::Path` in the resulting `Code`.
    Splice(Box<Expr>, Span),
}

/// Separates the written name of a type from what makes it unique in the
/// program, when another module declares a type of the same name.
pub const UNIQUE_NAME_MARKER: char = '$';

/// `name`, a type's name or path with its arguments, as the source writes it.
pub fn written_name(name: &str) -> String {
    let mut written = String::with_capacity(name.len());
    let mut hidden = false;
    for c in name.chars() {
        hidden = c == UNIQUE_NAME_MARKER || hidden && (c.is_alphanumeric() || c == '_');
        if !hidden {
            written.push(c);
        }
    }
    written
}

pub trait Visit {
    fn visit_module(&mut self, module: &Module) {
        walk_module(self, module);
    }

    fn visit_item(&mut self, item: &Item) {
        walk_item(self, item);
    }

    fn visit_fn_decl(&mut self, function: &FnDecl) {
        walk_fn_decl(self, function);
    }

    fn visit_block(&mut self, block: &Block) {
        walk_block(self, block);
    }

    fn visit_stmt(&mut self, statement: &Stmt) {
        walk_stmt(self, statement);
    }

    fn visit_expr(&mut self, expr: &Expr) {
        walk_expr(self, expr);
    }

    fn visit_literal(&mut self, _literal: &Literal) {}
}

pub trait MutVisit {
    fn visit_module_mut(&mut self, module: &mut Module) {
        walk_module_mut(self, module);
    }

    fn visit_item_mut(&mut self, item: &mut Item) {
        walk_item_mut(self, item);
    }

    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        walk_expr_mut(self, expr);
    }

    fn visit_fn_decl_mut(&mut self, function: &mut FnDecl) {
        walk_fn_decl_mut(self, function);
    }

    /// Each type written in an item or an expression, outermost only:
    /// `walk_ty_mut` goes into its parts.
    fn visit_ty_mut(&mut self, _ty: &mut Ty) {}

    /// Each pattern, outermost only: `walk_pat_mut` goes into its parts.
    fn visit_pat_mut(&mut self, _pattern: &mut Pat) {}
}

pub fn walk_module<V: Visit + ?Sized>(visitor: &mut V, module: &Module) {
    for item in &module.items {
        visitor.visit_item(item);
    }
}

pub fn walk_item<V: Visit + ?Sized>(visitor: &mut V, item: &Item) {
    match item {
        Item::Fn(function) => visitor.visit_fn_decl(function),
        Item::Struct(decl) => {
            for method in &decl.methods {
                visitor.visit_fn_decl(method);
            }
            for constant in &decl.consts {
                visitor.visit_expr(&constant.value);
            }
        }
        Item::Enum(decl) => {
            for method in &decl.methods {
                visitor.visit_fn_decl(method);
            }
            for constant in &decl.consts {
                visitor.visit_expr(&constant.value);
            }
        }
        Item::Methods(decl) => {
            for method in &decl.methods {
                visitor.visit_fn_decl(method);
            }
            for constant in &decl.consts {
                visitor.visit_expr(&constant.value);
            }
        }
        Item::Const(constant) => visitor.visit_expr(&constant.value),
        Item::Trait(_) | Item::Use(_) | Item::Extern(_) => {}
    }
}

pub fn walk_fn_decl<V: Visit + ?Sized>(visitor: &mut V, function: &FnDecl) {
    visitor.visit_block(&function.body);
}

pub fn walk_block<V: Visit + ?Sized>(visitor: &mut V, block: &Block) {
    for statement in &block.stmts {
        visitor.visit_stmt(statement);
    }
    if let Some(tail) = &block.tail {
        visitor.visit_expr(tail);
    }
}

pub fn walk_stmt<V: Visit + ?Sized>(visitor: &mut V, statement: &Stmt) {
    match statement {
        Stmt::Let(statement) => {
            if let Some(value) = &statement.value {
                visitor.visit_expr(value);
            }
        }
        Stmt::Expr(expr) => visitor.visit_expr(expr),
        Stmt::Item(item) => visitor.visit_item(item),
    }
}

pub fn walk_expr<V: Visit + ?Sized>(visitor: &mut V, expr: &Expr) {
    match expr {
        Expr::Literal(literal, _) => visitor.visit_literal(literal),
        Expr::Ident(_, _) | Expr::Continue(_) => {}
        Expr::Block(block) => visitor.visit_block(block),
        Expr::Unsafe(block, _) => visitor.visit_block(block),
        Expr::If { condition, then_branch, else_branch, .. } => {
            visitor.visit_expr(condition);
            visitor.visit_block(then_branch);
            if let Some(else_branch) = else_branch {
                visitor.visit_expr(else_branch);
            }
        }
        Expr::Loop { body, .. } => visitor.visit_block(body),
        Expr::While { condition, body, .. } => {
            visitor.visit_expr(condition);
            visitor.visit_block(body);
        }
        Expr::Match { scrutinee, arms, .. } => {
            visitor.visit_expr(scrutinee);
            for arm in arms {
                walk_arm(visitor, arm);
            }
        }
        Expr::Call { callee, args, .. } => {
            visitor.visit_expr(callee);
            for arg in args {
                visitor.visit_expr(arg);
            }
        }
        Expr::MethodCall { receiver, args, .. } => {
            visitor.visit_expr(receiver);
            for arg in args {
                visitor.visit_expr(arg);
            }
        }
        Expr::AssociatedCall { args, .. } => {
            for arg in args {
                visitor.visit_expr(arg);
            }
        }
        Expr::Binary { left, right, .. } => {
            visitor.visit_expr(left);
            visitor.visit_expr(right);
        }
        Expr::Unary { expr, .. } => visitor.visit_expr(expr),
        Expr::Assign { target, value, .. } => {
            visitor.visit_expr(target);
            visitor.visit_expr(value);
        }
        Expr::Field { base, .. } => visitor.visit_expr(base),
        Expr::Index { base, index, .. } => {
            visitor.visit_expr(base);
            for index_expr in index {
                visitor.visit_expr(index_expr);
            }
        }
        Expr::Return(value, _) | Expr::Break(value, _) => {
            if let Some(value) = value {
                visitor.visit_expr(value);
            }
        }
        Expr::Spawn { expr, .. } | Expr::Comptime { expr, .. } | Expr::Splice(expr, _) => visitor.visit_expr(expr),
        Expr::Closure { body, .. } => visitor.visit_expr(body),
        Expr::Quote(body, _) => walk_quote_body(visitor, body),
        Expr::Select { arms, default, .. } => {
            for arm in arms {
                visitor.visit_expr(&arm.operation);
                visitor.visit_block(&arm.body);
            }
            if let Some(default) = default {
                visitor.visit_block(default);
            }
        }
        Expr::Yield(expr, _) => visitor.visit_expr(expr),
        Expr::StructLiteral { fields, .. } => {
            for (_, value) in fields {
                visitor.visit_expr(value);
            }
        }
        Expr::Borrow { expr, .. } => visitor.visit_expr(expr),
        Expr::Tuple(items, _) | Expr::Array(items, _) => {
            for item in items {
                visitor.visit_expr(item);
            }
        }
        Expr::ArrayRepeat { value, .. } => visitor.visit_expr(value),
        Expr::Try { expr, .. } => visitor.visit_expr(expr),
        Expr::Cast { expr, .. } => visitor.visit_expr(expr),
    }
}

pub fn walk_module_mut<V: MutVisit + ?Sized>(visitor: &mut V, module: &mut Module) {
    for item in &mut module.items {
        visitor.visit_item_mut(item);
    }
}

pub fn walk_item_mut<V: MutVisit + ?Sized>(visitor: &mut V, item: &mut Item) {
    match item {
        Item::Fn(function) => visitor.visit_fn_decl_mut(function),
        Item::Struct(decl) => {
            walk_generics_mut(visitor, &mut decl.generics);
            for field in &mut decl.fields {
                visitor.visit_ty_mut(&mut field.ty);
            }
            walk_assoc_types_mut(visitor, &mut decl.assoc_types);
            walk_members_mut(visitor, &mut decl.methods, &mut decl.consts);
        }
        Item::Enum(decl) => {
            walk_generics_mut(visitor, &mut decl.generics);
            for variant in &mut decl.variants {
                match &mut variant.fields {
                    VariantFields::Unit => {}
                    VariantFields::Tuple(types) => types.iter_mut().for_each(|ty| visitor.visit_ty_mut(ty)),
                    VariantFields::Struct(fields) => {
                        fields.iter_mut().for_each(|field| visitor.visit_ty_mut(&mut field.ty));
                    }
                }
            }
            walk_members_mut(visitor, &mut decl.methods, &mut decl.consts);
        }
        Item::Methods(decl) => {
            walk_generics_mut(visitor, &mut decl.generics);
            visitor.visit_ty_mut(&mut decl.target);
            if let Some(ty) = &mut decl.trait_ref {
                visitor.visit_ty_mut(ty);
            }
            walk_assoc_types_mut(visitor, &mut decl.assoc_types);
            walk_members_mut(visitor, &mut decl.methods, &mut decl.consts);
        }
        Item::Const(constant) => walk_const_mut(visitor, constant),
        Item::Trait(decl) => {
            walk_generics_mut(visitor, &mut decl.generics);
            for method in &mut decl.methods {
                walk_signature_mut(visitor, &mut method.generics, &mut method.params, &mut method.return_ty);
                if let Some(body) = &mut method.body {
                    walk_block_mut(visitor, body);
                }
            }
            walk_assoc_types_mut(visitor, &mut decl.assoc_types);
            walk_members_mut(visitor, &mut [], &mut decl.consts);
        }
        Item::Extern(block) => {
            for function in &mut block.functions {
                walk_signature_mut(visitor, &mut function.generics, &mut function.params, &mut function.return_ty);
            }
        }
        Item::Use(_) => {}
    }
}

/// A function's signature, then its body.
pub fn walk_fn_decl_mut<V: MutVisit + ?Sized>(visitor: &mut V, function: &mut FnDecl) {
    walk_signature_mut(visitor, &mut function.generics, &mut function.params, &mut function.return_ty);
    walk_block_mut(visitor, &mut function.body);
}

fn walk_members_mut<V: MutVisit + ?Sized>(visitor: &mut V, methods: &mut [FnDecl], consts: &mut [ConstDecl]) {
    for method in methods {
        visitor.visit_fn_decl_mut(method);
    }
    for constant in consts {
        walk_const_mut(visitor, constant);
    }
}

fn walk_const_mut<V: MutVisit + ?Sized>(visitor: &mut V, constant: &mut ConstDecl) {
    visitor.visit_ty_mut(&mut constant.ty);
    visitor.visit_expr_mut(&mut constant.value);
}

fn walk_assoc_types_mut<V: MutVisit + ?Sized>(visitor: &mut V, types: &mut [AssocTypeDecl]) {
    for decl in types {
        decl.bounds.iter_mut().chain(&mut decl.default).for_each(|ty| visitor.visit_ty_mut(ty));
    }
}

fn walk_signature_mut<V: MutVisit + ?Sized>(
    visitor: &mut V,
    generics: &mut [GenericParam],
    params: &mut [Param],
    return_ty: &mut Option<Ty>,
) {
    walk_generics_mut(visitor, generics);
    for param in params {
        visitor.visit_pat_mut(&mut param.pattern);
        visitor.visit_ty_mut(&mut param.ty);
    }
    if let Some(ty) = return_ty {
        visitor.visit_ty_mut(ty);
    }
}

fn walk_generics_mut<V: MutVisit + ?Sized>(visitor: &mut V, generics: &mut [GenericParam]) {
    for param in generics {
        if let GenericParamKind::Const(ty) | GenericParamKind::ConstPack(ty) = &mut param.kind {
            visitor.visit_ty_mut(ty);
        }
        param.bounds.iter_mut().for_each(|bound| visitor.visit_ty_mut(bound));
    }
}

/// The types `ty` is made of.
pub fn walk_ty_mut<V: MutVisit + ?Sized>(visitor: &mut V, ty: &mut Ty) {
    match ty {
        Ty::Generic { args, .. } | Ty::Dyn { args, .. } | Ty::Tuple(args, _) | Ty::Array(args, _) => {
            args.iter_mut().for_each(|arg| visitor.visit_ty_mut(arg));
        }
        Ty::Slice(ty, _) | Ty::Borrow { ty, .. } | Ty::RawPointer { ty, .. } | Ty::AssocBinding(_, ty, _) => {
            visitor.visit_ty_mut(ty);
        }
        Ty::Fn { params, return_ty, .. } => {
            params.iter_mut().for_each(|param| visitor.visit_ty_mut(param));
            if let Some(ty) = return_ty {
                visitor.visit_ty_mut(ty);
            }
        }
        Ty::Const(expr, _) | Ty::Splice(expr, _) => visitor.visit_expr_mut(expr),
        Ty::Path(..) | Ty::Infer(_) | Ty::Never(_) | Ty::DynDim(_) | Ty::Expand(..) | Ty::Existential(..) => {}
    }
}

/// The patterns `pattern` is made of.
pub fn walk_pat_mut<V: MutVisit + ?Sized>(visitor: &mut V, pattern: &mut Pat) {
    match pattern {
        Pat::Tuple(items, _) | Pat::Enum { fields: items, .. } | Pat::Or(items, _) => {
            items.iter_mut().for_each(|item| visitor.visit_pat_mut(item));
        }
        Pat::Struct { fields, .. } => fields.iter_mut().for_each(|(_, pattern)| visitor.visit_pat_mut(pattern)),
        Pat::Range { start, end, .. } => {
            visitor.visit_pat_mut(start);
            visitor.visit_pat_mut(end);
        }
        Pat::Binding { pattern, .. } | Pat::Reference { pattern, .. } => visitor.visit_pat_mut(pattern),
        Pat::Splice(expr, _) => visitor.visit_expr_mut(expr),
        Pat::Ident(..) | Pat::Wildcard(_) | Pat::Literal(..) => {}
    }
}

pub fn walk_block_mut<V: MutVisit + ?Sized>(visitor: &mut V, block: &mut Block) {
    for statement in &mut block.stmts {
        match statement {
            Stmt::Let(statement) => {
                visitor.visit_pat_mut(&mut statement.pattern);
                if let Some(ty) = &mut statement.ty {
                    visitor.visit_ty_mut(ty);
                }
                if let Some(value) = &mut statement.value {
                    visitor.visit_expr_mut(value);
                }
            }
            Stmt::Expr(expr) => visitor.visit_expr_mut(expr),
            Stmt::Item(item) => visitor.visit_item_mut(item),
        }
    }
    if let Some(tail) = &mut block.tail {
        visitor.visit_expr_mut(tail);
    }
}

pub fn walk_expr_mut<V: MutVisit + ?Sized>(visitor: &mut V, expr: &mut Expr) {
    match expr {
        Expr::Literal(_, _) | Expr::Ident(_, _) | Expr::Continue(_) => {}
        Expr::Block(block) => walk_block_mut(visitor, block),
        Expr::Unsafe(block, _) => walk_block_mut(visitor, block),
        Expr::If { condition, then_branch, else_branch, .. } => {
            visitor.visit_expr_mut(condition);
            walk_block_mut(visitor, then_branch);
            if let Some(else_branch) = else_branch {
                visitor.visit_expr_mut(else_branch);
            }
        }
        Expr::Loop { body, .. } => walk_block_mut(visitor, body),
        Expr::While { condition, body, .. } => {
            visitor.visit_expr_mut(condition);
            walk_block_mut(visitor, body);
        }
        Expr::Match { scrutinee, arms, .. } => {
            visitor.visit_expr_mut(scrutinee);
            arms.iter_mut().for_each(|arm| walk_arm_mut(visitor, arm));
        }
        Expr::Call { callee, type_args, args, .. } => {
            visitor.visit_expr_mut(callee);
            type_args.iter_mut().for_each(|ty| visitor.visit_ty_mut(ty));
            args.iter_mut().for_each(|arg| visitor.visit_expr_mut(arg));
        }
        Expr::MethodCall { receiver, type_args, args, .. } => {
            visitor.visit_expr_mut(receiver);
            type_args.iter_mut().for_each(|ty| visitor.visit_ty_mut(ty));
            args.iter_mut().for_each(|arg| visitor.visit_expr_mut(arg));
        }
        Expr::AssociatedCall { ty, args, .. } => {
            visitor.visit_ty_mut(ty);
            args.iter_mut().for_each(|arg| visitor.visit_expr_mut(arg));
        }
        Expr::Binary { left, right, .. } => {
            visitor.visit_expr_mut(left);
            visitor.visit_expr_mut(right);
        }
        Expr::Unary { expr, .. } => visitor.visit_expr_mut(expr),
        Expr::Assign { target, value, .. } => {
            visitor.visit_expr_mut(target);
            visitor.visit_expr_mut(value);
        }
        Expr::Field { base, .. } => visitor.visit_expr_mut(base),
        Expr::Index { base, index, .. } => {
            visitor.visit_expr_mut(base);
            for index_expr in index {
                visitor.visit_expr_mut(index_expr);
            }
        }
        Expr::Return(value, _) | Expr::Break(value, _) => {
            if let Some(value) = value {
                visitor.visit_expr_mut(value);
            }
        }
        Expr::Spawn { expr, .. } | Expr::Comptime { expr, .. } | Expr::Splice(expr, _) => visitor.visit_expr_mut(expr),
        Expr::Closure { params, body, .. } => {
            for param in params {
                visitor.visit_pat_mut(&mut param.pattern);
                if let Some(ty) = &mut param.ty {
                    visitor.visit_ty_mut(ty);
                }
            }
            visitor.visit_expr_mut(body);
        }
        Expr::Quote(body, _) => match body.as_mut() {
            QuoteBody::Item(item) => visitor.visit_item_mut(item),
            QuoteBody::Expr(expr) | QuoteBody::Field(_, expr) => visitor.visit_expr_mut(expr),
            QuoteBody::Arm(arm) => walk_arm_mut(visitor, arm),
        },
        Expr::Select { arms, default, .. } => {
            for arm in arms {
                arm.binding.iter_mut().for_each(|binding| visitor.visit_pat_mut(binding));
                visitor.visit_expr_mut(&mut arm.operation);
                walk_block_mut(visitor, &mut arm.body);
            }
            if let Some(default) = default {
                walk_block_mut(visitor, default);
            }
        }
        Expr::Yield(expr, _) => visitor.visit_expr_mut(expr),
        Expr::StructLiteral { ty, fields, .. } => {
            visitor.visit_ty_mut(ty);
            for (_, value) in fields {
                visitor.visit_expr_mut(value);
            }
        }
        Expr::Tuple(items, _) | Expr::Array(items, _) => {
            items.iter_mut().for_each(|item| visitor.visit_expr_mut(item));
        }
        Expr::ArrayRepeat { value, len, .. } => {
            visitor.visit_expr_mut(value);
            visitor.visit_ty_mut(len);
        }
        Expr::Borrow { expr, .. } | Expr::Try { expr, .. } => visitor.visit_expr_mut(expr),
        Expr::Cast { expr, ty, .. } => {
            visitor.visit_expr_mut(expr);
            visitor.visit_ty_mut(ty);
        }
    }
}

/// A match arm's pattern, then its guard and its body.
pub fn walk_arm_mut<V: MutVisit + ?Sized>(visitor: &mut V, arm: &mut MatchArm) {
    visitor.visit_pat_mut(&mut arm.pattern);
    if let Some(guard) = &mut arm.guard {
        visitor.visit_expr_mut(guard);
    }
    visitor.visit_expr_mut(&mut arm.body);
}

pub fn visit_template_ty_splices(body: &QuoteBody, f: &mut dyn FnMut(&Expr)) {
    struct Finder<'f>(&'f mut dyn FnMut(&Expr));
    impl Finder<'_> {
        fn ty(&mut self, ty: &Ty) {
            match ty {
                Ty::Splice(inner, _) => (self.0)(inner),
                Ty::Generic { args, .. } | Ty::Tuple(args, _) | Ty::Array(args, _) => {
                    for arg in args {
                        self.ty(arg);
                    }
                }
                Ty::AssocBinding(_, inner, _)
                | Ty::Slice(inner, _)
                | Ty::Borrow { ty: inner, .. }
                | Ty::RawPointer { ty: inner, .. } => self.ty(inner),
                Ty::Fn { params, return_ty, .. } => {
                    for param in params {
                        self.ty(param);
                    }
                    if let Some(return_ty) = return_ty {
                        self.ty(return_ty);
                    }
                }
                Ty::Path(..)
                | Ty::Dyn { .. }
                | Ty::Infer(_)
                | Ty::Never(_)
                | Ty::Const(..)
                | Ty::DynDim(_)
                | Ty::Expand(..)
                | Ty::Existential(..) => {}
            }
        }
    }
    impl Visit for Finder<'_> {
        fn visit_item(&mut self, item: &Item) {
            if let Item::Methods(block) = item {
                self.ty(&block.target);
                if let Some(trait_ref) = &block.trait_ref {
                    self.ty(trait_ref);
                }
                block.assoc_types.iter().filter_map(|assoc| assoc.default.as_ref()).for_each(|ty| self.ty(ty));
            }
            walk_item(self, item);
        }

        fn visit_fn_decl(&mut self, function: &FnDecl) {
            if let Some(splice) = &function.name_splice {
                (self.0)(splice);
            }
            for param in &function.params {
                self.ty(&param.ty);
            }
            if let Some(return_ty) = &function.return_ty {
                self.ty(return_ty);
            }
            walk_fn_decl(self, function);
        }

        fn visit_stmt(&mut self, statement: &Stmt) {
            if let Stmt::Let(statement) = statement
                && let Some(ty) = &statement.ty
            {
                self.ty(ty);
            }
            walk_stmt(self, statement);
        }

        fn visit_expr(&mut self, expr: &Expr) {
            match expr {
                Expr::Quote(..) | Expr::Splice(..) => return,
                Expr::AssociatedCall { ty, .. } | Expr::StructLiteral { ty, .. } | Expr::Cast { ty, .. } => self.ty(ty),
                Expr::Call { type_args, .. } | Expr::MethodCall { type_args, .. } => {
                    for ty in type_args {
                        self.ty(ty);
                    }
                }
                Expr::Closure { params, .. } => {
                    for ty in params.iter().filter_map(|param| param.ty.as_ref()) {
                        self.ty(ty);
                    }
                }
                _ => {}
            }
            walk_expr(self, expr);
        }
    }
    let mut finder = Finder(f);
    walk_quote_body(&mut finder, body);
}
