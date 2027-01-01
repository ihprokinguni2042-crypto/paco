//! What every name of a program means.
//!
//! The type checker says what each expression is. This walks the same tree and
//! adds, for each identifier of the source, the definition it stands for. A
//! definition is known by the place of its name, so two analyses of programs
//! that share a file agree on it.

use std::collections::{HashMap, HashSet};

use paco_diag::Reporter;
use paco_span::{FileId, SourceMap, Span};
use paco_syntax::ast::{
    Attribute, AttributeArg, Block, ClosureParam, ConstDecl, Expr, FnDecl, FnSignature, GenericParam, GenericParamKind,
    Item, MatchArm, MethodsBlock, Module, Param, Pat, QuoteBody, Stmt, Ty, UsePathKind, VariantFields,
    base_method_name, copy_bounded, has_derive, written_name,
};
use paco_syntax::defaults::is_default_block;
use paco_syntax::fmt::format_ty;
use paco_syntax::lex::{Token, TokenKind, lex};
use paco_syntax::parse::{expr_span, pat_span};
use paco_types::{Type, TypedModule};

use super::super::DiscoveredFile;

/// Some bytes of a file.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct Place {
    pub(crate) file: FileId,
    pub(crate) start: usize,
    pub(crate) end: usize,
}

impl Place {
    /// Whether an editor's cursor at `offset` is on it. It is also when it is
    /// right after the last byte.
    pub(crate) fn touches(&self, file: FileId, offset: usize) -> bool {
        self.file == file && self.start <= offset && offset <= self.end
    }
}

pub(crate) type DefId = usize;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Kind {
    Module,
    Function,
    Method,
    Struct,
    Enum,
    Trait,
    Field,
    Variant,
    Const,
    TypeParam,
    AssocType,
    Param,
    Local,
}

pub(crate) struct Def {
    pub(crate) kind: Kind,
    pub(crate) name: String,
    /// `geo/shape::area`, `geo/shape::Rect::width`; a local's own name.
    pub(crate) path: String,
    /// Where its name is written.
    pub(crate) place: Place,
    /// Everything it is made of.
    pub(crate) whole: Place,
    /// One line of Paco, or a type with its fields.
    pub(crate) signature: String,
    pub(crate) doc: String,
    pub(crate) is_pub: bool,
    /// The type, trait, enum or function it is a part of.
    pub(crate) owner: Option<DefId>,
    /// The bytes where a local can be named.
    pub(crate) scope: Option<Place>,
    pub(crate) ty: Option<Type>,
    /// The parts of the signature, of a function or a method.
    pub(crate) function: Option<Signature>,
}

#[derive(Clone, Debug)]
pub(crate) struct Signature {
    /// Each type parameter, and what it must satisfy.
    pub(crate) generics: Vec<(String, Vec<String>)>,
    pub(crate) params: Vec<Parameter>,
    /// `()` when it returns nothing.
    pub(crate) returns: String,
}

#[derive(Clone, Debug)]
pub(crate) struct Parameter {
    pub(crate) name: String,
    pub(crate) ty: String,
    /// `copy`, `move`, `borrow` or `borrow_mut`: what a call does to the value.
    pub(crate) mode: &'static str,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum UseKind {
    Declaration,
    Call,
    Read,
    Write,
    Type,
    Pattern,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Use {
    pub(crate) place: Place,
    pub(crate) def: DefId,
    pub(crate) kind: UseKind,
    /// `P { x }` names the field and the variable with one word. This is the
    /// use of the field, and the variable has one of its own.
    pub(crate) shorthand: bool,
}

/// What one module of the program declares.
#[derive(Default)]
pub(crate) struct Names {
    /// The module as a definition, when a file declares it.
    pub(crate) def: Option<DefId>,
    pub(crate) items: HashMap<String, DefId>,
    /// Each module it imports, by the name its `use` binds.
    pub(crate) imports: HashMap<String, usize>,
    pub(crate) files: Vec<FileId>,
}

#[derive(Default)]
pub(crate) struct Index {
    pub(crate) defs: Vec<Def>,
    /// In the order of the source, and one or two for each identifier.
    pub(crate) uses: Vec<Use>,
    /// The type of each expression.
    pub(crate) types: Vec<(Place, Type)>,
    /// The entry module, then the ones it imports, then the prelude.
    pub(crate) modules: Vec<Names>,
    /// Which module every other one sees without importing it.
    pub(crate) prelude: Option<usize>,
    /// The fields, methods, variants and constants of each type and trait, by
    /// the type's name in the program and their own.
    pub(crate) members: HashMap<String, HashMap<String, DefId>>,
}

impl Index {
    /// The uses of the identifier at `offset`: two for a shorthand field.
    pub(crate) fn uses_at(&self, file: FileId, offset: usize) -> impl Iterator<Item = &Use> {
        let from = self.uses.partition_point(|found| (found.place.file, found.place.end) < (file, offset));
        self.uses[from..].iter().take_while(move |found| found.place.touches(file, offset))
    }

    /// The smallest expression at `offset`, and its type.
    pub(crate) fn type_at(&self, file: FileId, offset: usize) -> Option<&(Place, Type)> {
        let around = self.types.iter().filter(|(place, _)| place.touches(file, offset));
        around.min_by_key(|(place, _)| place.end - place.start)
    }

    /// The items of a file and the parts of each, in the order of the source.
    /// A method of a `methods` block stands by itself.
    pub(crate) fn outline(&self, file: FileId) -> Vec<(&Def, Vec<&Def>)> {
        let is_listed = |def: &Def| {
            def.place.file == file && !matches!(def.kind, Kind::Local | Kind::Param | Kind::TypeParam | Kind::Module)
        };
        let is_inside =
            |def: &Def, owner: &Def| owner.whole.start <= def.whole.start && def.whole.end <= owner.whole.end;
        let is_part = |def: &Def| {
            def.owner.is_some_and(|owner| self.defs[owner].place.file == file && is_inside(def, &self.defs[owner]))
        };
        let items = self.defs.iter().enumerate().filter(|(_, def)| is_listed(def) && !is_part(def));
        let mut items: Vec<(&Def, Vec<&Def>)> = items
            .map(|(id, item)| {
                let parts = self.defs.iter().filter(|def| def.owner == Some(id) && is_listed(def) && is_part(def));
                (item, parts.collect())
            })
            .collect();
        items.sort_by_key(|(item, _)| item.place);
        items
    }

    pub(crate) fn uses_of(&self, def: DefId) -> impl Iterator<Item = &Use> {
        self.uses.iter().filter(move |found| found.def == def)
    }
}

/// `ty` as the source writes it.
pub(crate) fn type_text(ty: &Type) -> String {
    written_name(&ty.name())
}

/// The name of a type or a trait in the program, without its module.
pub(super) fn last_segment(name: &str) -> &str {
    name.split('<').next().unwrap_or(name).rsplit("::").next().unwrap_or(name)
}

/// The name `Index::members` has the parts of `ty` under.
pub(crate) fn owner_name(ty: &Type) -> Option<String> {
    match ty {
        Type::Struct(name, _) | Type::Enum(name, _) | Type::Dyn(name) => Some(last_segment(name).to_string()),
        Type::Borrow { ty, .. } => owner_name(ty),
        Type::Slice(_) => Some("[]".to_string()),
        Type::Array(_) => Some("[;]".to_string()),
        Type::Int(_) | Type::Float(_) | Type::Bool | Type::String | Type::Char => Some(ty.name()),
        _ => None,
    }
}

fn target_name(ty: &Ty) -> Option<String> {
    match ty {
        Ty::Path(path, _) | Ty::Generic { path, .. } => path.last().cloned(),
        Ty::Slice(..) => Some("[]".to_string()),
        Ty::Array(..) => Some("[;]".to_string()),
        Ty::Borrow { ty, .. } => target_name(ty),
        _ => None,
    }
}

struct SourceTokens {
    tokens: Vec<Token>,
    /// Where each line starts.
    lines: Vec<usize>,
}

/// What is in scope where the walk is.
#[derive(Default)]
struct Context {
    module: usize,
    generics: Vec<(String, Option<DefId>, Vec<String>)>,
    /// The type or trait whose body it is in.
    owner: Option<String>,
    function: Option<DefId>,
    /// Where the innermost block ends.
    scope_end: usize,
}

pub(crate) struct Builder<'a> {
    sources: &'a SourceMap,
    files: Vec<SourceTokens>,
    modules: Vec<(&'a Module, usize)>,
    index: Index,
    by_place: HashMap<(FileId, usize), DefId>,
    /// The definition each local of the module being walked has.
    locals: HashMap<paco_resolve::LocalId, DefId>,
    params: HashMap<DefId, Vec<DefId>>,
    context: Context,
    /// The types whose values are copied.
    copied: HashSet<String>,
}

/// The type or trait some methods are declared for.
struct Owner<'o> {
    name: &'o str,
    def: Option<DefId>,
    path: String,
    generics: &'o [GenericParam],
}

impl<'a> Builder<'a> {
    /// `written` says how many items of each module are in its source, the
    /// entry's first: after them come the ones derives made.
    pub(crate) fn new(
        sources: &'a SourceMap,
        (entry, entry_path): (&'a Module, &str),
        discovered: &'a [DiscoveredFile],
        prelude: Option<&'a Module>,
        written: &[usize],
    ) -> Self {
        let files = (0..)
            .map_while(|file| sources.source(FileId::new(file)).map(|text| (FileId::new(file), text)))
            .map(|(file, text)| SourceTokens {
                tokens: lex(text, file, &mut Reporter::new()),
                lines: std::iter::once(0).chain(text.match_indices('\n').map(|(at, _)| at + 1)).collect(),
            })
            .collect();
        let mut modules = vec![(entry, String::new(), entry_path.to_string())];
        modules.extend(discovered.iter().map(|file| (&file.module, file.qualifier.clone(), file.use_path.clone())));
        let mut builder = Self {
            sources,
            files,
            modules: Vec::new(),
            index: Index::default(),
            by_place: HashMap::new(),
            locals: HashMap::new(),
            params: HashMap::new(),
            context: Context::default(),
            copied: HashSet::new(),
        };
        builder.index.prelude = prelude.map(|_| modules.len());
        modules.extend(prelude.map(|prelude| (prelude, "core".to_string(), "stdlib::core".to_string())));
        // The modules of projects are written `geo/shape`.
        let decls = modules.iter().flat_map(|(module, ..)| &module.items).filter_map(|item| match item {
            Item::Use(decl) if decl.kind == UsePathKind::Domain => decl.path.last(),
            _ => None,
        });
        let of_projects: HashSet<&String> = decls.collect();
        for (_, name, path) in modules.iter_mut().skip(1) {
            if of_projects.contains(name) && !path.starts_with("stdlib::") {
                *path = path.replace("::", "/");
            }
        }
        for item in modules.iter().flat_map(|(module, ..)| &module.items) {
            let copied = match item {
                Item::Struct(decl) if decl.is_copy() => &decl.name,
                Item::Enum(decl) if has_derive(&decl.attrs, "Copy") => &decl.name,
                _ => continue,
            };
            builder.copied.insert(copied.clone());
        }
        for (at, (module, _, path)) in modules.iter().enumerate() {
            let count = written.get(at).copied().unwrap_or(module.items.len());
            builder.modules.push((module, count));
            builder.declare_module(at, path, &module.items[..count]);
        }
        let named: HashMap<&str, usize> =
            modules.iter().enumerate().skip(1).map(|(at, (_, name, _))| (name.as_str(), at)).collect();
        for (at, (module, ..)) in modules.iter().enumerate() {
            for item in &module.items {
                let Item::Use(decl) = item else { continue };
                if let Some(&target) = decl.path.last().and_then(|name| named.get(name.as_str())) {
                    // `resolve_imports` gave each path the module's own name.
                    let bound = decl.path.last().cloned().unwrap_or_default();
                    builder.index.modules[at].imports.insert(bound, target);
                    builder.name_import(decl.span, target);
                }
            }
        }
        builder
    }

    pub(crate) fn finish(mut self) -> Index {
        self.index.uses.sort_by_key(|found| (found.place, !found.shorthand));
        self.index.uses.dedup_by_key(|found| (found.place, found.shorthand));
        self.index
    }

    // Places and texts.

    fn place(&self, span: Span) -> Place {
        // Everything in the index is counted from the start of its file.
        let span = self.sources.in_file(span).unwrap_or(span);
        Place { file: span.file_id(), start: span.start(), end: span.end() }
    }

    fn tokens_in(&self, place: Place) -> &[Token] {
        let Some(file) = self.files.get(place.file.index()) else { return &[] };
        let from = file.tokens.partition_point(|token| token.span.start() < place.start);
        let to = file.tokens.partition_point(|token| token.span.end() <= place.end);
        file.tokens.get(from..to).unwrap_or(&[])
    }

    /// The first `name` written in `place`.
    fn find(&self, place: Place, name: &str) -> Option<Place> {
        let token = self.tokens_in(place).iter().find(|token| token.lexeme == name)?;
        Some(self.place(token.span))
    }

    fn text(&self, place: Place) -> &'a str {
        self.sources.source(place.file).and_then(|text| text.get(place.start..place.end)).unwrap_or("")
    }

    fn line(&self, place: Place) -> usize {
        self.files.get(place.file.index()).map_or(0, |file| file.lines.partition_point(|&start| start <= place.start))
    }

    /// The `///` lines right above what starts at `place`, without the marks.
    fn doc(&self, place: Place) -> String {
        let Some(file) = self.files.get(place.file.index()) else { return String::new() };
        let text = self.sources.source(place.file).unwrap_or("");
        let mut lines = Vec::new();
        for line in (1..self.line(place)).rev() {
            let end = file.lines.get(line).copied().unwrap_or(text.len());
            let start = if line == 1 { paco_span::mark_len(text) } else { file.lines[line - 1] };
            let written = text[start..end].trim();
            if let Some(doc) = written.strip_prefix("///") {
                lines.push(doc.strip_prefix(' ').unwrap_or(doc));
            } else if !(lines.is_empty() && written.starts_with("#[")) {
                break;
            }
        }
        lines.reverse();
        lines.join("\n")
    }

    /// The source from `place` to `end` on one line.
    fn one_line(&self, place: Place, end: usize) -> String {
        let text = self.text(Place { end: end.max(place.start), ..place });
        let joined = text.split_whitespace().collect::<Vec<_>>().join(" ");
        joined.replace("( ", "(").replace(", )", ")").replace(" )", ")").trim_end_matches([';', ' ']).to_string()
    }

    // Definitions.

    fn define(&mut self, name: &str, kind: Kind, whole: Place, signature: String) -> Option<DefId> {
        let written = written_name(base_method_name(name));
        let place = self.find(whole, &written)?;
        if let Some(&known) = self.by_place.get(&(place.file, place.start)) {
            return Some(known);
        }
        let id = self.index.defs.len();
        self.by_place.insert((place.file, place.start), id);
        self.index.defs.push(Def {
            kind,
            path: written.clone(),
            name: written,
            place,
            whole,
            signature,
            doc: self.doc(whole),
            is_pub: false,
            owner: None,
            scope: None,
            ty: None,
            function: None,
        });
        self.index.uses.push(Use { place, def: id, kind: UseKind::Declaration, shorthand: false });
        Some(id)
    }

    fn declare_module(&mut self, at: usize, path: &str, items: &'a [Item]) {
        let mut names = Names::default();
        for span in items.iter().map(item_span) {
            if !names.files.contains(&span.file_id()) {
                names.files.push(span.file_id());
            }
        }
        let first = names.files.first().copied().or((at == 0).then_some(FileId::ROOT));
        if let Some(file) = first {
            let tokens = self.files.get(file.index()).map_or(&[][..], |file| &file.tokens);
            let declared = match tokens {
                [keyword, name, ..] if keyword.kind == TokenKind::Module => self.place(name.span),
                _ => Place { file, start: 0, end: 0 },
            };
            let id = self.index.defs.len();
            self.index.defs.push(Def {
                kind: Kind::Module,
                name: path.rsplit("::").next().unwrap_or(path).to_string(),
                path: path.to_string(),
                place: declared,
                whole: declared,
                signature: format!("module {path}"),
                doc: String::new(),
                is_pub: true,
                owner: None,
                scope: None,
                ty: None,
                function: None,
            });
            if declared.end > 0 {
                self.index.uses.push(Use { place: declared, def: id, kind: UseKind::Declaration, shorthand: false });
            }
            names.def = Some(id);
        }
        for item in items {
            self.declare_item(item, path, &mut names);
        }
        self.index.modules.push(names);
    }

    fn declare_item(&mut self, item: &'a Item, module: &str, names: &mut Names) {
        let whole = self.place(item_span(item));
        let declared = match item {
            Item::Fn(function) => {
                let signature = self.function_signature(function);
                self.define(&function.name, Kind::Function, whole, signature).map(|id| {
                    self.index.defs[id].function = Some(self.parts(FunctionParts::from(function), &[]));
                    (id, &function.name, function.is_pub)
                })
            }
            Item::Const(decl) => {
                let signature = visible(decl.is_pub, self.one_line(whole, whole.end));
                self.define(&decl.name, Kind::Const, whole, signature).map(|id| (id, &decl.name, decl.is_pub))
            }
            Item::Struct(decl) => {
                let fields: Vec<_> = decl.fields.iter().map(|field| (self.place(field.span), field.is_pub)).collect();
                let signature = self.type_signature(whole, &fields, decl.is_pub);
                let id = self.define(&decl.name, Kind::Struct, whole, signature);
                if let Some(id) = id {
                    self.context.owner = Some(decl.name.clone());
                    for (field, (place, is_pub)) in decl.fields.iter().zip(fields) {
                        let signature = visible(is_pub, self.one_line(place, place.end));
                        self.member(&decl.name, id, &field.name, Kind::Field, place, signature, is_pub);
                    }
                    let owner = self.owner(&decl.name, id, &decl.generics);
                    self.members(&owner, &decl.methods, &decl.consts, false);
                    self.assoc_types(&decl.name, id, &decl.assoc_types);
                }
                id.map(|id| (id, &decl.name, decl.is_pub))
            }
            Item::Enum(decl) => {
                let variants: Vec<_> = decl.variants.iter().map(|variant| (self.place(variant.span), false)).collect();
                let signature = self.type_signature(whole, &variants, decl.is_pub);
                let id = self.define(&decl.name, Kind::Enum, whole, signature);
                if let Some(id) = id {
                    for (variant, (place, _)) in decl.variants.iter().zip(variants) {
                        let signature = format!("{}::{}", written_name(&decl.name), self.one_line(place, place.end));
                        let variant_id =
                            self.member(&decl.name, id, &variant.name, Kind::Variant, place, signature, true);
                        if let (Some(variant_id), VariantFields::Struct(fields)) = (variant_id, &variant.fields) {
                            let owner = format!("{}::{}", decl.name, variant.name);
                            for field in fields {
                                let place = self.place(field.span);
                                let signature = self.one_line(place, place.end);
                                self.member(&owner, variant_id, &field.name, Kind::Field, place, signature, true);
                            }
                        }
                    }
                    let owner = self.owner(&decl.name, id, &decl.generics);
                    self.members(&owner, &decl.methods, &decl.consts, false);
                    self.assoc_types(&decl.name, id, &decl.assoc_types);
                }
                id.map(|id| (id, &decl.name, decl.is_pub))
            }
            Item::Trait(decl) => {
                let signature = self.type_signature(whole, &[], decl.is_pub);
                let id = self.define(&decl.name, Kind::Trait, whole, signature);
                if let Some(id) = id {
                    for method in &decl.methods {
                        let place = self.place(method.span);
                        let end = method.body.as_ref().map_or(place.end, |body| self.place(body.span).start);
                        let signature = self.one_line(place, end);
                        let method_id = self.member(&decl.name, id, &method.name, Kind::Method, place, signature, true);
                        if let Some(method_id) = method_id {
                            let parts = self.parts(FunctionParts::from(method), &decl.generics);
                            self.index.defs[method_id].function = Some(parts);
                        }
                    }
                    let owner = self.owner(&decl.name, id, &decl.generics);
                    self.members(&owner, &[], &decl.consts, true);
                    self.assoc_types(&decl.name, id, &decl.assoc_types);
                }
                id.map(|id| (id, &decl.name, decl.is_pub))
            }
            Item::Methods(block) if !is_default_block(block) => {
                self.declare_methods(block, module, names);
                None
            }
            Item::Extern(block) => {
                for function in &block.functions {
                    let place = self.place(function.span);
                    let signature = format!("extern \"{}\" {}", block.abi, self.one_line(place, place.end));
                    if let Some(id) = self.define(&function.name, Kind::Function, place, signature) {
                        self.index.defs[id].function = Some(self.parts(FunctionParts::from(function), &[]));
                        self.publish(id, module, true);
                        names.items.insert(function.name.clone(), id);
                    }
                }
                None
            }
            Item::Methods(_) | Item::Use(_) => None,
        };
        if let Some((id, name, is_pub)) = declared {
            self.publish(id, module, is_pub);
            names.items.insert(name.clone(), id);
        }
    }

    fn declare_methods(&mut self, block: &'a MethodsBlock, module: &str, names: &Names) {
        let Some(target) = target_name(&block.target) else { return };
        let def = names.items.get(&target).copied();
        let path = match def {
            Some(def) => self.index.defs[def].path.clone(),
            None if module.is_empty() => written_name(&target),
            // `stdlib::string` is the module of the methods of `string`.
            None if module.rsplit([':', '/']).next() == Some(target.as_str()) => module.to_string(),
            None => format!("{module}::{}", written_name(&target)),
        };
        let owner = Owner { name: &target, def, path, generics: &block.generics };
        self.members(&owner, &block.methods, &block.consts, block.trait_ref.is_some());
    }

    /// Gives an item, and what was declared inside it, its path.
    fn publish(&mut self, id: DefId, module: &str, is_pub: bool) {
        self.index.defs[id].is_pub = is_pub;
        let name = &self.index.defs[id].name;
        self.index.defs[id].path = if module.is_empty() { name.clone() } else { format!("{module}::{name}") };
        for part in id + 1..self.index.defs.len() {
            if let Some(owner) = self.index.defs[part].owner {
                self.index.defs[part].path = format!("{}::{}", self.index.defs[owner].path, self.index.defs[part].name);
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn member(
        &mut self,
        of: &str,
        owner: DefId,
        name: &str,
        kind: Kind,
        whole: Place,
        signature: String,
        is_pub: bool,
    ) -> Option<DefId> {
        let id = self.define(name, kind, whole, signature)?;
        self.index.defs[id].owner = Some(owner);
        self.index.defs[id].is_pub = is_pub;
        self.add_member(of, name, id, false);
        Some(id)
    }

    /// A type's own method wins over one of a `methods T: Trait` block.
    fn add_member(&mut self, of: &str, name: &str, id: DefId, of_trait: bool) {
        let members = self.index.members.entry(of.to_string()).or_default();
        let name = base_method_name(name).to_string();
        if of_trait {
            members.entry(name).or_insert(id);
        } else {
            members.insert(name, id);
        }
    }

    fn owner<'o>(&self, name: &'o str, def: DefId, generics: &'o [GenericParam]) -> Owner<'o> {
        Owner { name, def: Some(def), path: self.index.defs[def].path.clone(), generics }
    }

    fn members(&mut self, owner: &Owner<'_>, methods: &'a [FnDecl], consts: &'a [ConstDecl], of_trait: bool) {
        for method in methods {
            let signature = self.function_signature(method);
            if let Some(id) = self.define(&method.name, Kind::Method, self.place(method.span), signature) {
                self.index.defs[id].function = Some(self.parts(FunctionParts::from(method), owner.generics));
                let def = &mut self.index.defs[id];
                (def.owner, def.is_pub, def.path) = (owner.def, method.is_pub, format!("{}::{}", owner.path, def.name));
                self.add_member(owner.name, &method.name, id, of_trait);
            }
        }
        for constant in consts {
            let place = self.place(constant.span);
            let signature = visible(constant.is_pub, self.one_line(place, place.end));
            if let Some(id) = self.define(&constant.name, Kind::Const, place, signature) {
                let def = &mut self.index.defs[id];
                (def.owner, def.is_pub, def.path) =
                    (owner.def, constant.is_pub, format!("{}::{}", owner.path, def.name));
                self.add_member(owner.name, &constant.name, id, of_trait);
            }
        }
    }

    fn assoc_types(&mut self, of: &str, owner: DefId, types: &'a [paco_syntax::ast::AssocTypeDecl]) {
        for assoc in types {
            let place = self.place(assoc.span);
            let signature = self.one_line(place, place.end);
            self.member(of, owner, &assoc.name, Kind::AssocType, place, signature, true);
        }
    }

    /// `outer` has the type parameters of the type the function is in.
    fn parts(&self, function: FunctionParts<'_>, outer: &[GenericParam]) -> Signature {
        let text = |ty: &Ty| written_name(&format_ty(ty));
        let generics = function.generics.iter().filter(|param| !matches!(param.kind, GenericParamKind::Projection));
        let mut copied: HashSet<&str> = self.copied.iter().map(String::as_str).collect();
        let bounded = copy_bounded(function.generics).into_iter().chain(copy_bounded(outer)).collect::<Vec<_>>();
        copied.extend(bounded.iter().map(String::as_str));
        let params = function.params.iter().map(|param| Parameter {
            name: match &param.pattern {
                Pat::Ident(name, _) => name.clone(),
                pattern => self.text(self.place(pat_span(pattern))).to_string(),
            },
            ty: text(&param.ty),
            mode: match &param.ty {
                Ty::Borrow { mutable: true, .. } => "borrow_mut",
                Ty::Borrow { .. } => "borrow",
                ty if is_copied(ty, &copied) => "copy",
                _ => "move",
            },
        });
        Signature {
            generics: generics.map(|param| (param.name.clone(), param.bounds.iter().map(text).collect())).collect(),
            params: params.collect(),
            returns: function.return_ty.map_or_else(|| "()".to_string(), text),
        }
    }

    fn function_signature(&self, function: &FnDecl) -> String {
        let (place, body) = (self.place(function.span), self.place(function.body.span));
        let modifiers = [
            (function.is_pub, "pub "),
            (function.is_comptime, "comptime "),
            (function.is_iter, "iter "),
            (function.is_unsafe, "unsafe "),
        ];
        let modifiers: String = modifiers.iter().filter(|(on, _)| *on).map(|(_, text)| *text).collect();
        let abi = function.extern_abi.as_ref().map_or_else(String::new, |abi| format!("extern \"{abi}\" "));
        format!("{modifiers}{abi}{}", self.one_line(place, body.start))
    }

    /// A type's header, with the parts of it at `parts` one on each line.
    fn type_signature(&self, whole: Place, parts: &[(Place, bool)], is_pub: bool) -> String {
        let open = self.tokens_in(whole).iter().find(|token| token.kind == TokenKind::LeftBrace);
        let header = visible(is_pub, self.one_line(whole, open.map_or(whole.end, |open| open.span.start())));
        if parts.is_empty() {
            return header;
        }
        let parts: Vec<String> = parts
            .iter()
            .map(|(place, is_pub)| format!("    {},\n", visible(*is_pub, self.one_line(*place, place.end))))
            .collect();
        format!("{header} {{\n{}}}", parts.concat())
    }

    // Uses.

    fn add_use(&mut self, place: Place, def: DefId, kind: UseKind) {
        self.index.uses.push(Use { place, def, kind, shorthand: false });
    }

    /// The last name of a `use` line's path is the module.
    fn name_import(&mut self, span: Span, target: usize) {
        let Some(def) = self.index.modules[target].def else { return };
        let tokens = self.tokens_in(self.place(span));
        let path = tokens.iter().take_while(|token| token.kind != TokenKind::As);
        if let Some(last) = path.filter(|token| token.kind == TokenKind::Identifier).last() {
            let place = self.place(last.span);
            self.add_use(place, def, UseKind::Read);
        }
    }

    fn item_named(&self, name: &str) -> Option<DefId> {
        let own = self.index.modules.get(self.context.module)?.items.get(name);
        own.or_else(|| self.index.modules.last()?.items.get(name)).copied()
    }

    /// The enum variant a pattern or an expression names by itself.
    fn variant_named(&self, name: &str) -> Option<DefId> {
        if !name.starts_with(|c: char| c.is_uppercase()) {
            return None;
        }
        let modules = [self.index.modules.get(self.context.module), self.index.modules.last()];
        modules.into_iter().flatten().find_map(|module| {
            let mut enums = module.items.iter().filter(|(_, id)| self.index.defs[**id].kind == Kind::Enum);
            enums.find_map(|(owner, _)| {
                self.member_named(owner, name).filter(|id| self.index.defs[*id].kind == Kind::Variant)
            })
        })
    }

    fn member_named(&self, of: &str, name: &str) -> Option<DefId> {
        self.index.members.get(of)?.get(base_method_name(name)).copied()
    }

    fn method_of(&self, ty: &Type, name: &str) -> Option<DefId> {
        match ty {
            Type::Borrow { ty, .. } => self.method_of(ty, name),
            Type::Generic(param) => {
                let (_, _, bounds) = self.context.generics.iter().rev().find(|(known, ..)| known == param)?;
                bounds.iter().find_map(|bound| self.member_named(bound, name))
            }
            _ => self.member_named(&owner_name(ty)?, name).or_else(|| match ty {
                Type::Struct(_, args) => match args.as_slice() {
                    [held] if matches!(owner_name(ty).as_deref(), Some("Box" | "Rc" | "Arc")) => {
                        self.method_of(held, name)
                    }
                    _ => None,
                },
                _ => None,
            }),
        }
    }

    /// Records what each name of `path` means, which is written at the start
    /// of `place`, and returns what the last one does.
    fn path(&mut self, path: &[String], place: Place, kind: UseKind) -> Option<DefId> {
        let mut words = Vec::new();
        for token in self.tokens_in(place) {
            match token.kind {
                TokenKind::Identifier => words.push((self.place(token.span), token.lexeme.clone())),
                TokenKind::ColonColon | TokenKind::Dyn | TokenKind::Ampersand => {}
                _ => break,
            }
            if words.len() == path.len() {
                break;
            }
        }
        // The span of some paths is the one of their last word.
        while words.len() < path.len()
            && let Some((first, _)) = words.first()
            && let Some(before) = self.word_before(*first)
        {
            words.insert(0, before);
        }
        let mut found: Option<DefId> = None;
        let mut owner: Option<String> = None;
        let mut module = None;
        for (at, name) in path.iter().enumerate() {
            let is_last = at + 1 == path.len();
            let next = if at == 0 {
                let generic = self.context.generics.iter().rev().find(|(known, ..)| known == name);
                if let Some((_, def, bounds)) = generic {
                    owner = bounds.first().cloned();
                    *def
                } else if !is_last && let Some(&target) = self.index.modules[self.context.module].imports.get(name) {
                    module = Some(target);
                    self.index.modules[target].def
                } else {
                    self.item_named(name)
                }
            } else if let Some(target) = module.take() {
                self.index.modules[target].items.get(name).copied()
            } else {
                owner.as_ref().and_then(|owner| self.member_named(owner, name))
            };
            if let Some(def) = next {
                match self.index.defs[def].kind {
                    Kind::Module | Kind::TypeParam => {}
                    Kind::Variant => owner = owner.map(|owner| format!("{owner}::{name}")),
                    _ => owner = Some(name.clone()),
                }
                // `Self` and what a derive writes have no word of their own.
                let written = &self.index.defs[def].name;
                if let Some((word, lexeme)) = words.get(at)
                    && (lexeme == written || self.index.defs[def].kind == Kind::Module || lexeme == "Self")
                {
                    self.add_use(*word, def, if is_last { kind } else { UseKind::Type });
                }
            } else if at == 0 {
                owner = Some(name.clone());
            }
            found = next;
        }
        found
    }

    /// `a`, for the `b` of `a::b`.
    fn word_before(&self, word: Place) -> Option<(Place, String)> {
        let tokens = &self.files.get(word.file.index())?.tokens;
        let at = tokens.partition_point(|token| token.span.start() < word.start);
        match &tokens[at.checked_sub(2)?..at] {
            [name, colons] if name.kind == TokenKind::Identifier && colons.kind == TokenKind::ColonColon => {
                Some((self.place(name.span), name.lexeme.clone()))
            }
            _ => None,
        }
    }

    /// The owner `Index::members` knows the last name of a type's path by.
    fn owner_of_path(&self, path: &[String]) -> String {
        match path {
            [.., owner, name] if self.member_named(owner, name).is_some() => format!("{owner}::{name}"),
            [.., name] => name.clone(),
            [] => String::new(),
        }
    }

    /// The names of the fields written between the braces of `place`, with
    /// whether each also is the variable that has its value.
    fn field_words(&self, place: Place) -> Vec<(Place, String, bool)> {
        let tokens = self.tokens_in(place);
        let mut words = Vec::new();
        let mut depth = 0usize;
        for (at, token) in tokens.iter().enumerate() {
            match token.kind {
                TokenKind::LeftBrace | TokenKind::LeftParen | TokenKind::LeftBracket => depth += 1,
                TokenKind::RightBrace | TokenKind::RightParen | TokenKind::RightBracket => {
                    depth = depth.saturating_sub(1)
                }
                TokenKind::Identifier if depth == 1 && at > 0 => {
                    let starts = matches!(tokens[at - 1].kind, TokenKind::LeftBrace | TokenKind::Comma);
                    let next = tokens.get(at + 1).map(|next| next.kind);
                    if starts {
                        words.push((self.place(token.span), token.lexeme.clone(), next != Some(TokenKind::Colon)));
                    }
                }
                _ => {}
            }
        }
        words
    }

    fn fields_of(&mut self, owner: &str, place: Place, kind: UseKind) {
        for (word, name, shorthand) in self.field_words(place) {
            if let Some(def) = self.member_named(owner, &name) {
                self.index.uses.push(Use { place: word, def, kind, shorthand });
            }
        }
    }

    // The walk over a checked module.

    /// Adds what the names of module number `at` mean. The prelude is only
    /// declared: nobody edits it through its uses.
    pub(crate) fn module(&mut self, at: usize, typed: &TypedModule<'_>) {
        let Some(&(module, written)) = self.modules.get(at) else { return };
        self.locals.clear();
        self.context = Context { module: at, ..Context::default() };
        for item in &module.items[..written] {
            self.item(item, typed);
        }
    }

    fn attrs(&mut self, attrs: &[Attribute]) {
        for arg in attrs.iter().flat_map(|attr| &attr.args) {
            if let AttributeArg::Path(path, span) = arg {
                self.path(path, self.place(*span), UseKind::Type);
            }
        }
    }

    fn item(&mut self, item: &'a Item, typed: &TypedModule<'_>) {
        let whole = self.place(item_span(item));
        let outer = self.context.generics.len();
        match item {
            Item::Fn(function) => self.function(function, typed),
            Item::Struct(decl) => {
                self.attrs(&decl.attrs);
                self.generics(&decl.generics, whole);
                decl.fields.iter().for_each(|field| self.ty(&field.ty, typed));
                self.assoc_defaults(&decl.assoc_types, typed);
                decl.consts.iter().for_each(|constant| self.constant(constant, typed));
                decl.methods.iter().for_each(|method| self.function(method, typed));
            }
            Item::Enum(decl) => {
                self.attrs(&decl.attrs);
                self.generics(&decl.generics, whole);
                for variant in &decl.variants {
                    variant.fields.types().into_iter().for_each(|ty| self.ty(ty, typed));
                }
                self.assoc_defaults(&decl.assoc_types, typed);
                decl.consts.iter().for_each(|constant| self.constant(constant, typed));
                decl.methods.iter().for_each(|method| self.function(method, typed));
            }
            Item::Trait(decl) => {
                self.attrs(&decl.attrs);
                self.generics(&decl.generics, whole);
                self.context.generics.push(("Self".to_string(), None, vec![decl.name.clone()]));
                self.assoc_defaults(&decl.assoc_types, typed);
                decl.methods
                    .iter()
                    .filter(|method| method.body.is_none())
                    .for_each(|method| self.signature(method, typed));
            }
            Item::Methods(block) => {
                self.attrs(&block.attrs);
                if is_default_block(block) {
                    let bounds = block.generics.first().map_or_else(Vec::new, bounds_of);
                    self.context.generics.push(("Self".to_string(), None, bounds));
                    self.generics(&block.generics[1.min(block.generics.len())..], whole);
                } else {
                    self.generics(&block.generics, whole);
                    self.ty(&block.target, typed);
                    block.trait_ref.iter().for_each(|ty| self.ty(ty, typed));
                    self.assoc_defaults(&block.assoc_types, typed);
                    if let Some(Ty::Path(path, _) | Ty::Generic { path, .. }) = &block.trait_ref {
                        for assoc in &block.assoc_types {
                            self.assoc_type_of(path, &assoc.name, self.place(assoc.span));
                        }
                    }
                    block.consts.iter().for_each(|constant| self.constant(constant, typed));
                }
                block.methods.iter().for_each(|method| self.function(method, typed));
            }
            Item::Const(decl) => self.constant(decl, typed),
            Item::Extern(block) => block.functions.iter().for_each(|function| self.signature(function, typed)),
            Item::Use(_) => {}
        }
        self.context.generics.truncate(outer);
    }

    /// The name in `place` is the associated type of the trait at `path`.
    fn assoc_type_of(&mut self, path: &[String], name: &str, place: Place) {
        let def = path.last().and_then(|owner| self.member_named(owner, name));
        if let (Some(def), Some(word)) = (def, self.find(place, name)) {
            self.add_use(word, def, UseKind::Type);
        }
    }

    fn assoc_defaults(&mut self, types: &'a [paco_syntax::ast::AssocTypeDecl], typed: &TypedModule<'_>) {
        types.iter().flat_map(|assoc| &assoc.bounds).for_each(|bound| self.plain_ty(bound));
        types.iter().filter_map(|assoc| assoc.default.as_ref()).for_each(|ty| self.ty(ty, typed));
    }

    fn generics(&mut self, generics: &'a [GenericParam], whole: Place) {
        for param in generics {
            let place = self.place(param.span);
            let def = if matches!(param.kind, GenericParamKind::Lifetime | GenericParamKind::Projection) {
                None
            } else {
                let signature = self.one_line(place, place.end);
                self.define(&param.name, Kind::TypeParam, place, signature)
            };
            if let Some(def) = def {
                self.index.defs[def].scope = Some(whole);
            }
            self.context.generics.push((param.name.clone(), def, bounds_of(param)));
        }
        for bound in generics.iter().flat_map(|param| &param.bounds) {
            self.plain_ty(bound);
        }
    }

    fn signature(&mut self, function: &'a FnSignature, typed: &TypedModule<'_>) {
        let outer = self.context.generics.len();
        self.generics(&function.generics, self.place(function.span));
        for param in &function.params {
            self.ty(&param.ty, typed);
        }
        function.return_ty.iter().for_each(|ty| self.ty(ty, typed));
        self.context.generics.truncate(outer);
    }

    fn function(&mut self, function: &'a FnDecl, typed: &TypedModule<'_>) {
        let whole = self.place(function.span);
        let written = written_name(base_method_name(&function.name));
        let def = self.find(whole, &written).and_then(|place| self.by_place.get(&(place.file, place.start)).copied());
        let outer = self.context.generics.len();
        let (scope_end, enclosing) = (self.context.scope_end, self.context.function);
        self.attrs(&function.attrs);
        self.generics(&function.generics, whole);
        self.context.scope_end = whole.end;
        self.context.function = def;
        let mut params = Vec::new();
        for param in &function.params {
            params.extend(self.param(param, typed));
        }
        if let Some(def) = def {
            self.params.insert(def, params);
        }
        function.return_ty.iter().for_each(|ty| self.ty(ty, typed));
        self.block(&function.body, typed);
        (self.context.scope_end, self.context.function) = (scope_end, enclosing);
        self.context.generics.truncate(outer);
    }

    fn param(&mut self, param: &'a Param, typed: &TypedModule<'_>) -> Option<DefId> {
        self.ty(&param.ty, typed);
        let start = self.place(param.span).start;
        let first = self.index.defs.len();
        self.pattern(&param.pattern, Kind::Param, start, typed);
        let def = (self.index.defs.len() > first).then_some(first)?;
        if matches!(param.pattern, Pat::Ident(..)) {
            self.index.defs[def].ty = typed.type_of_param(param).cloned();
        }
        Some(def)
    }

    fn constant(&mut self, constant: &'a ConstDecl, typed: &TypedModule<'_>) {
        self.ty(&constant.ty, typed);
        self.context.scope_end = self.place(constant.span).end;
        self.expr(&constant.value, typed);
    }

    fn block(&mut self, block: &'a Block, typed: &TypedModule<'_>) {
        let end = self.place(block.span).end;
        let outer = std::mem::replace(&mut self.context.scope_end, end);
        for statement in &block.stmts {
            match statement {
                Stmt::Let(statement) => {
                    statement.ty.iter().for_each(|ty| self.ty(ty, typed));
                    statement.value.iter().for_each(|value| self.expr(value, typed));
                    let first = self.index.defs.len();
                    self.pattern(&statement.pattern, Kind::Local, self.place(statement.span).end, typed);
                    if let (Pat::Ident(..), Some(value)) = (&statement.pattern, &statement.value)
                        && statement.ty.is_none()
                        && let Some(def) = self.index.defs.get_mut(first)
                    {
                        def.ty = typed.type_of(value).cloned();
                    }
                }
                Stmt::Expr(expr) => self.expr(expr, typed),
                Stmt::Item(item) => self.item(item, typed),
            }
        }
        block.tail.iter().for_each(|tail| self.expr(tail, typed));
        self.context.scope_end = outer;
    }

    fn local(&mut self, name: &str, span: Span, kind: Kind, from: usize, typed: &TypedModule<'_>) {
        let Some(id) = typed.locals().get(name, span) else { return };
        let Some(word) = self.find(self.place(span), name) else { return };
        if let Some(&def) = self.locals.get(&id) {
            self.add_use(word, def, UseKind::Pattern);
            return;
        }
        if let Some(def) = self.define(name, kind, word, name.to_string()) {
            self.locals.insert(id, def);
            let scope = Place { file: word.file, start: from, end: self.context.scope_end };
            let owner = self.context.function;
            let def = &mut self.index.defs[def];
            (def.scope, def.owner, def.doc) = (Some(scope), owner, String::new());
        }
    }

    /// Declares the names `pattern` binds, which can be used after `from`.
    fn pattern(&mut self, pattern: &'a Pat, kind: Kind, from: usize, typed: &TypedModule<'_>) {
        let place = self.place(pat_span(pattern));
        match pattern {
            Pat::Ident(name, span) => match self.variant_named(name) {
                Some(def) => {
                    if let Some(word) = self.find(place, name) {
                        self.add_use(word, def, UseKind::Pattern);
                    }
                }
                None => self.local(name, *span, kind, from, typed),
            },
            Pat::Binding { name, pattern, span } => {
                self.local(name, *span, kind, from, typed);
                self.pattern(pattern, kind, from, typed);
            }
            Pat::Tuple(items, _) | Pat::Or(items, _) => {
                items.iter().for_each(|item| self.pattern(item, kind, from, typed));
            }
            Pat::Enum { path, fields, .. } => {
                self.pattern_path(path, place);
                fields.iter().for_each(|field| self.pattern(field, kind, from, typed));
            }
            Pat::Struct { path, fields, .. } => {
                self.pattern_path(path, place);
                let owner = self.owner_of_path(path);
                self.fields_of(&owner, place, UseKind::Pattern);
                fields.iter().for_each(|(_, field)| self.pattern(field, kind, from, typed));
            }
            Pat::Reference { pattern, .. } => self.pattern(pattern, kind, from, typed),
            Pat::Splice(expr, _) => self.expr(expr, typed),
            Pat::Wildcard(_) | Pat::Literal(..) | Pat::Range { .. } => {}
        }
    }

    fn pattern_path(&mut self, path: &[String], place: Place) {
        if let [name] = path
            && let Some(def) = self.variant_named(name)
        {
            if let Some(word) = self.find(place, name) {
                self.add_use(word, def, UseKind::Pattern);
            }
            return;
        }
        self.path(path, place, UseKind::Pattern);
    }

    /// A type outside of any expression the checker saw.
    fn plain_ty(&mut self, ty: &Ty) {
        let place = self.place(paco_syntax::parse::ty_span(ty));
        match ty {
            Ty::Path(path, _) => {
                self.path(path, place, UseKind::Type);
            }
            Ty::Generic { path, args, .. } | Ty::Dyn { trait_path: path, args, .. } => {
                self.path(path, place, UseKind::Type);
                for arg in args {
                    // The `Item` of `Iter<Item = T>`.
                    if let Ty::AssocBinding(name, _, span) = arg {
                        self.assoc_type_of(path, name, self.place(*span));
                    }
                    self.plain_ty(arg);
                }
            }
            Ty::Tuple(items, _) | Ty::Array(items, _) => items.iter().for_each(|item| self.plain_ty(item)),
            Ty::Slice(ty, _) | Ty::Borrow { ty, .. } | Ty::RawPointer { ty, .. } | Ty::AssocBinding(_, ty, _) => {
                self.plain_ty(ty);
            }
            Ty::Fn { params, return_ty, .. } => {
                params.iter().for_each(|param| self.plain_ty(param));
                return_ty.iter().for_each(|ty| self.plain_ty(ty));
            }
            Ty::Const(expr, _) => {
                if let Expr::Ident(name, span) = expr.as_ref() {
                    self.path(std::slice::from_ref(name), self.place(*span), UseKind::Read);
                }
            }
            Ty::Expand(name, _) => {
                self.path(std::slice::from_ref(name), place, UseKind::Type);
            }
            Ty::Infer(_) | Ty::Never(_) | Ty::DynDim(_) | Ty::Existential(..) | Ty::Splice(..) => {}
        }
    }

    fn ty(&mut self, ty: &'a Ty, typed: &TypedModule<'_>) {
        if let Ty::Splice(expr, _) = ty {
            self.expr(expr, typed);
        }
        self.plain_ty(ty);
    }

    /// The uses of an expression that is only a name.
    fn ident(&mut self, name: &str, span: Span, kind: UseKind, typed: &TypedModule<'_>) -> Option<DefId> {
        let word = self.find(self.place(span), name)?;
        let def = match typed.locals().get(name, span) {
            Some(id) => self.locals.get(&id).copied(),
            None => self.item_named(name).or_else(|| self.variant_named(name)),
        }
        .or_else(|| self.context.generics.iter().rev().find(|(known, ..)| known == name)?.1)?;
        self.add_use(word, def, kind);
        Some(def)
    }

    /// The names in front of a call's arguments are those of the parameters.
    fn arg_names(&mut self, callee: Option<DefId>, names: &[paco_syntax::ast::ArgName]) {
        for name in names {
            let params = callee.and_then(|callee| self.params.get(&callee));
            let param =
                params.and_then(|params| params.iter().find(|param| self.index.defs[**param].name == name.name));
            if let Some(&param) = param {
                self.add_use(self.place(name.span), param, UseKind::Read);
            }
        }
    }

    fn exprs(&mut self, exprs: &'a [Expr], typed: &TypedModule<'_>) {
        exprs.iter().for_each(|expr| self.expr(expr, typed));
    }

    fn expr(&mut self, expr: &'a Expr, typed: &TypedModule<'_>) {
        self.expr_as(expr, UseKind::Read, typed);
    }

    #[allow(clippy::too_many_lines)]
    fn expr_as(&mut self, expr: &'a Expr, kind: UseKind, typed: &TypedModule<'_>) {
        let place = self.place(expr_span(expr));
        if let Some(ty) = typed.type_of(expr).filter(|ty| !matches!(ty, Type::Error | Type::Unknown)) {
            self.index.types.push((place, ty.clone()));
        }
        match expr {
            Expr::Literal(..) | Expr::Continue(_) => {}
            Expr::Ident(name, span) => {
                let def = self.ident(name, *span, kind, typed);
                if let Some(def) = def.filter(|&def| matches!(self.index.defs[def].kind, Kind::Local | Kind::Param))
                    && self.index.defs[def].ty.is_none()
                {
                    self.index.defs[def].ty = typed.type_of(expr).cloned();
                }
            }
            Expr::Block(block) | Expr::Unsafe(block, _) => self.block(block, typed),
            Expr::Loop { body, .. } => self.block(body, typed),
            Expr::If { condition, then_branch, else_branch, .. } => {
                self.expr(condition, typed);
                self.block(then_branch, typed);
                else_branch.iter().for_each(|branch| self.expr(branch, typed));
            }
            Expr::While { condition, body, .. } => {
                self.expr(condition, typed);
                self.block(body, typed);
            }
            Expr::Match { scrutinee, arms, .. } => {
                self.expr(scrutinee, typed);
                arms.iter().for_each(|arm| self.arm(arm, typed));
            }
            Expr::Call { callee, type_args, args, names, .. } => {
                self.expr_as(callee, UseKind::Call, typed);
                type_args.iter().for_each(|ty| self.ty(ty, typed));
                self.exprs(args, typed);
                let called = match callee.as_ref() {
                    Expr::Ident(name, _) => self.item_named(name),
                    _ => None,
                };
                self.arg_names(called, names);
            }
            Expr::MethodCall { receiver, method, name_span, type_args, args, names, .. } => {
                self.expr(receiver, typed);
                let def = typed.type_of(receiver).and_then(|ty| self.method_of(ty, method)).or_else(|| {
                    let call = typed.trait_call(expr)?;
                    self.member_named(last_segment(&call.trait_id), method)
                });
                if let Some(def) = def {
                    self.add_use(self.place(*name_span), def, UseKind::Call);
                }
                type_args.iter().for_each(|ty| self.ty(ty, typed));
                self.exprs(args, typed);
                self.arg_names(def, names);
            }
            Expr::AssociatedCall { ty, function, name_span, args, names, called, .. } => {
                let kind = if *called { UseKind::Call } else { kind };
                let def = self.associated(ty, function, self.place(*name_span), kind, typed);
                self.exprs(args, typed);
                self.arg_names(def, names);
            }
            Expr::Binary { left, right, .. } => {
                self.expr(left, typed);
                self.expr(right, typed);
            }
            Expr::Assign { target, value, op, .. } => {
                self.expr_as(target, UseKind::Write, typed);
                match (op, value.as_ref()) {
                    (Some(_), Expr::Binary { right, .. }) => self.expr(right, typed),
                    _ => self.expr(value, typed),
                }
            }
            Expr::Field { base, field, .. } => {
                self.expr(base, typed);
                let word = Place { start: place.end.saturating_sub(field.len()), ..place };
                if let Some(def) = typed.type_of(base).and_then(|ty| self.method_of(ty, field)) {
                    self.add_use(word, def, kind);
                }
            }
            Expr::Index { base, index, .. } => {
                self.expr(base, typed);
                self.exprs(index, typed);
            }
            Expr::Unary { expr, .. }
            | Expr::Try { expr, .. }
            | Expr::Spawn { expr, .. }
            | Expr::Comptime { expr, .. }
            | Expr::Splice(expr, _)
            | Expr::Yield(expr, _)
            | Expr::Borrow { expr, .. } => self.expr(expr, typed),
            Expr::Cast { expr, ty, .. } => {
                self.expr(expr, typed);
                self.ty(ty, typed);
            }
            Expr::ArrayRepeat { value, len, .. } => {
                self.expr(value, typed);
                self.ty(len, typed);
            }
            Expr::Return(value, _) | Expr::Break(value, _) => {
                value.iter().for_each(|value| self.expr(value, typed));
            }
            Expr::Closure { params, body, .. } => {
                let outer = std::mem::replace(&mut self.context.scope_end, place.end);
                for ClosureParam { pattern, ty, span } in params {
                    ty.iter().for_each(|ty| self.ty(ty, typed));
                    self.pattern(pattern, Kind::Param, self.place(*span).start, typed);
                }
                self.expr(body, typed);
                self.context.scope_end = outer;
            }
            Expr::Select { arms, default, .. } => {
                for arm in arms {
                    self.expr(&arm.operation, typed);
                    let end = self.place(arm.span).end;
                    let outer = std::mem::replace(&mut self.context.scope_end, end);
                    let from = self.place(arm.body.span).start;
                    arm.binding.iter().for_each(|binding| self.pattern(binding, Kind::Local, from, typed));
                    self.block(&arm.body, typed);
                    self.context.scope_end = outer;
                }
                default.iter().for_each(|block| self.block(block, typed));
            }
            // A template's names belong to where it is used.
            Expr::Quote(body, _) => {
                if let QuoteBody::Expr(Expr::Splice(expr, _)) = body.as_ref() {
                    self.expr(expr, typed);
                }
            }
            Expr::StructLiteral { ty, fields, .. } => {
                self.ty(ty, typed);
                if let Ty::Path(path, _) | Ty::Generic { path, .. } = ty {
                    let owner = self.owner_of_path(path);
                    self.fields_of(&owner, place, UseKind::Write);
                }
                fields.iter().for_each(|(_, value)| self.expr(value, typed));
            }
            Expr::Tuple(items, _) | Expr::Array(items, _) => self.exprs(items, typed),
        }
    }

    fn arm(&mut self, arm: &'a MatchArm, typed: &TypedModule<'_>) {
        let body = self.place(expr_span(&arm.body));
        let outer = std::mem::replace(&mut self.context.scope_end, body.end);
        let from = arm.guard.as_ref().map_or(body.start, |guard| self.place(expr_span(guard)).start);
        self.pattern(&arm.pattern, Kind::Local, from, typed);
        arm.guard.iter().for_each(|guard| self.expr(guard, typed));
        self.expr(&arm.body, typed);
        self.context.scope_end = outer;
    }

    /// `module::name`, `Type::name` or `module::Type::name`.
    fn associated(
        &mut self,
        ty: &'a Ty,
        name: &str,
        word: Place,
        kind: UseKind,
        typed: &TypedModule<'_>,
    ) -> Option<DefId> {
        let def = match ty {
            Ty::Path(path, span) => {
                if let [module] = path.as_slice()
                    && let Some(&target) = self.index.modules[self.context.module].imports.get(module)
                {
                    if let Some(def) = self.index.modules[target].def
                        && let Some(first) = self.tokens_in(self.place(*span)).first()
                        && first.kind == TokenKind::Identifier
                    {
                        self.add_use(self.place(first.span), def, UseKind::Read);
                    }
                    self.index.modules[target].items.get(name).copied()
                } else {
                    self.ty(ty, typed);
                    self.associated_member(path, name)
                }
            }
            Ty::Generic { path, .. } => {
                self.ty(ty, typed);
                self.associated_member(path, name)
            }
            _ => {
                self.ty(ty, typed);
                self.member_named(&target_name(ty)?, name)
            }
        }?;
        // `a..b` calls `Range::new`, which nobody wrote.
        if self.tokens_in(word).first().is_some_and(|token| token.lexeme == self.index.defs[def].name) {
            self.add_use(word, def, kind);
        }
        Some(def)
    }

    fn associated_member(&self, path: &[String], name: &str) -> Option<DefId> {
        let owner = path.last()?;
        self.member_named(owner, name).or_else(|| {
            let (_, _, bounds) = self.context.generics.iter().rev().find(|(known, ..)| known == owner)?;
            bounds.iter().find_map(|bound| self.member_named(bound, name))
        })
    }
}

fn bounds_of(param: &GenericParam) -> Vec<String> {
    param.bounds.iter().filter_map(target_name).collect()
}

/// What a function and a method without a body have in common.
struct FunctionParts<'f> {
    generics: &'f [GenericParam],
    params: &'f [Param],
    return_ty: Option<&'f Ty>,
}

impl<'f> From<&'f FnDecl> for FunctionParts<'f> {
    fn from(function: &'f FnDecl) -> Self {
        Self { generics: &function.generics, params: &function.params, return_ty: function.return_ty.as_ref() }
    }
}

impl<'f> From<&'f FnSignature> for FunctionParts<'f> {
    fn from(function: &'f FnSignature) -> Self {
        Self { generics: &function.generics, params: &function.params, return_ty: function.return_ty.as_ref() }
    }
}

/// Whether passing a `ty` leaves the caller its value. `copied` has the types
/// and the type parameters that are `Copy`.
fn is_copied(ty: &Ty, copied: &HashSet<&str>) -> bool {
    match ty {
        Ty::Path(path, _) => path.last().is_some_and(|name| {
            copied.contains(name.as_str()) || matches!(name.as_str(), "bool" | "char") || is_number(name)
        }),
        Ty::Generic { path, args, .. } => {
            path.last().is_some_and(|name| copied.contains(name.as_str()))
                && args.iter().all(|arg| is_copied(arg, copied))
        }
        Ty::Tuple(items, _) => items.iter().all(|item| is_copied(item, copied)),
        Ty::Array(args, _) => args.first().is_some_and(|item| is_copied(item, copied)),
        Ty::Borrow { mutable, .. } => !mutable,
        Ty::Fn { extern_abi, .. } => extern_abi.is_some(),
        Ty::RawPointer { .. } | Ty::Never(_) => true,
        _ => false,
    }
}

fn is_number(name: &str) -> bool {
    let is_int = matches!(name, "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64");
    is_int || paco_types::FloatWidth::from_name(name).is_some()
}

fn visible(is_pub: bool, text: String) -> String {
    if is_pub { format!("pub {text}") } else { text }
}

fn item_span(item: &Item) -> Span {
    match item {
        Item::Fn(function) => function.span,
        Item::Struct(decl) => decl.span,
        Item::Enum(decl) => decl.span,
        Item::Trait(decl) => decl.span,
        Item::Methods(block) => block.span,
        Item::Use(decl) => decl.span,
        Item::Const(decl) => decl.span,
        Item::Extern(block) => block.span,
    }
}
