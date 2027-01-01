//! AST → MIR lowering.

mod arrays;
mod callee;
mod cell;
mod closure;
mod equality;
mod hash;
mod named;
mod overflow;
mod vtable;

use std::collections::HashMap;

use paco_borrow::DropPlan;
use paco_diag::Diagnostic;
use paco_resolve::LocalId;
use paco_span::{Node, NodeId, NodeMap, Span};
use paco_syntax::ast::UnaryOp as AstUnOp;
use paco_syntax::ast::{
    BinaryOp, Block, CALL_METHOD, ClosureParam, ConstDecl, EnumDecl, Expr, FOR_CURSOR_PREFIX, FOR_ITER_METHOD, FnDecl,
    GenericParam, GenericParamKind, Item, LetStmt, Literal, MatchArm, Module, Pat, SelectArm, SelectOperation, Stmt,
    StructDecl, Ty, Visit, generic_names, walk_expr,
};
use paco_syntax::parse::expr_span;
use paco_types::{ConstPath, FloatWidth, IntWidth, Type, TypedModule};

use crate::body::{
    BasicBlock, BasicBlockId, BinOp, BlockSpans, Body, CallTarget, Constant, Local, LocalDecl, MathOp, Operand, Place,
    Profile, QuoteTemplate, Rvalue, Signature, Statement, Terminator, UnOp,
};
use crate::comptime::{ComptimeKey, ComptimeValue, splice_sites};
use crate::generator::RESUME_PARAMS;
use crate::impls::{ImplTable, block_owner, is_qualified, method_symbol, primitive_owner};
use crate::type_layout::TypeLayouts;
use closure::Captured;

/// The runtime entry an explicit `panic(message)` calls; codegen appends the
/// call's source location.
pub const PANIC_SYMBOL: &str = "paco_rt_panic";

/// Bytes a spawned task's result takes between the thunk and `join()`: one
/// `Statement::Store` slot, which holds an aggregate's heap box, not its bytes.
const RESULT_SLOT_LEN: i64 = 8;

/// Whether evaluating `expr` may write a place, call a function or run any
/// other code. Evaluation order fixes the value of an earlier operand before a
/// later one runs, so an earlier `Copy` operand followed by an effect is
/// copied to a temporary first. When in doubt, this returns `true`: the extra
/// copy is cheap, a wrong value is not.
fn has_effects(expr: &Expr) -> bool {
    match expr {
        Expr::Literal(..) | Expr::Ident(..) => false,
        Expr::Field { base, .. } => has_effects(base),
        Expr::Index { base, index, .. } => has_effects(base) || index.iter().any(has_effects),
        Expr::Borrow { expr, .. } | Expr::Unary { expr, .. } | Expr::Cast { expr, .. } => has_effects(expr),
        Expr::Binary { left, right, .. } => has_effects(left) || has_effects(right),
        Expr::Array(items, _) => items.iter().any(has_effects),
        Expr::ArrayRepeat { value, .. } => has_effects(value),
        _ => true,
    }
}

/// Every identifier `expr` references, in the order first encountered
/// (duplicates included — callers dedupe). Reuses `paco-syntax::ast::Visit`
/// instead of a hand-written recursive match over every `Expr` variant.
#[derive(Default)]
struct IdentCollector {
    names: Vec<(String, Span)>,
}

impl Visit for IdentCollector {
    fn visit_expr(&mut self, expr: &Expr) {
        if let Expr::Ident(name, span) = expr {
            self.names.push((name.clone(), *span));
        }
        walk_expr(self, expr);
    }
}

fn collect_referenced_idents(expr: &Expr) -> Vec<(String, Span)> {
    let mut collector = IdentCollector::default();
    collector.visit_expr(expr);
    collector.names
}

pub(crate) use callee::Callee;

pub struct TypeRegistry<'a> {
    enums: HashMap<String, &'a EnumDecl>,
    consts: HashMap<String, &'a Expr>,
    structs: HashMap<String, &'a StructDecl>,
    functions: HashMap<String, &'a FnDecl>,
    /// Methods of `methods` blocks, by `(type, method)`.
    extensions: HashMap<(String, String), &'a FnDecl>,
    own_qualifier: String,
    own_symbols: std::collections::HashSet<String>,
    /// `pub extern "C" fn`s, which keep their bare name as the linker symbol
    /// so C code can call them.
    exported_symbols: std::collections::HashSet<String>,
    /// Bare names the prelude (or another import written without a qualifier)
    /// puts in scope, mapped to the module-qualified symbol that defines them.
    imported_symbols: HashMap<String, String>,
    /// `Type::method` of each method an imported module adds to a type it does
    /// not declare, mapped to the symbol in the module that holds the block.
    added_methods: HashMap<String, String>,
    /// Symbols of the program (see `program_symbols`), for a generic body
    /// lowered in a module that doesn't declare the type it is given.
    global_symbols: HashMap<String, String>,
    /// The generic parameters of the `methods<T> []T` block.
    slice_generics: &'a [GenericParam],
    /// Those of the `methods<T, const N: i64> [T; N]` block.
    array_generics: &'a [GenericParam],
    /// The program's qualified blocks; `None` outside the driver, where the
    /// module being lowered is the whole program.
    impls: Option<std::sync::Arc<ImplTable<'a>>>,
    /// User types that derive `Copy`, by plain and qualified name. Kept empty
    /// for now: the shared predicate already reports them, but MIR treating a
    /// derived type as `Copy` exposes a drop-glue leak for `Vec<V>`
    /// (`core/derive_copy_struct`), so this set is populated only once that
    /// glue is fixed.
    copy_types: std::collections::HashSet<String>,
}

impl<'a> TypeRegistry<'a> {
    pub fn from_module(module: &'a Module) -> Self {
        Self::from_module_with_imports(module, &[])
    }

    pub fn from_module_with_imports(module: &'a Module, imports: &[(String, &'a Module)]) -> Self {
        let mut registry = Self {
            enums: HashMap::new(),
            consts: HashMap::new(),
            structs: HashMap::new(),
            functions: HashMap::new(),
            extensions: HashMap::new(),
            own_qualifier: String::new(),
            own_symbols: std::collections::HashSet::new(),
            exported_symbols: std::collections::HashSet::new(),
            imported_symbols: HashMap::new(),
            added_methods: HashMap::new(),
            global_symbols: HashMap::new(),
            slice_generics: &[],
            array_generics: &[],
            impls: None,
            copy_types: std::collections::HashSet::new(),
        };
        registry.collect_module(module, "");
        for (qualifier, imported_module) in imports {
            registry.collect_pub_items(imported_module, qualifier);
            if !qualifier.is_empty() {
                registry.collect_added_methods(imported_module, qualifier);
            }
            if qualifier.is_empty() {
                let prefix = imported_module.name.as_ref().map_or("core", |decl| decl.name.as_str());
                registry.collect_imported_symbols(imported_module, prefix);
            }
        }
        registry
    }

    /// Records the symbols of an imported module whose names the source
    /// writes bare (the prelude), so a call to `Range::new` reaches the
    /// `core::Range::new` body.
    fn collect_imported_symbols(&mut self, module: &'a Module, prefix: &str) {
        let mut record = |name: String, exported: bool| {
            if !exported {
                self.imported_symbols.insert(name.clone(), format!("{prefix}::{name}"));
            }
        };
        for item in &module.items {
            match item {
                Item::Fn(decl) if decl.is_pub => record(decl.name.clone(), decl.extern_abi.is_some()),
                Item::Struct(decl) if decl.is_pub => {
                    for method in &decl.methods {
                        record(format!("{}::{}", decl.name, method.name), false);
                    }
                }
                Item::Enum(decl) if decl.is_pub => {
                    for method in &decl.methods {
                        record(format!("{}::{}", decl.name, method.name), false);
                    }
                }
                Item::Methods(block) => {
                    if let Some(owner) = block_owner(&block.target)
                        && !is_primitive_type_name(&owner)
                    {
                        for method in &block.methods {
                            record(format!("{owner}::{}", method.name), false);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    /// Records the methods `module` adds to types it does not declare
    /// (`methods shapes::Sq { .. }`, `methods<T> Option<T> { .. }`).
    fn collect_added_methods(&mut self, module: &'a Module, qualifier: &str) {
        let declares = |owner: &str| {
            module.items.iter().any(|item| match item {
                Item::Struct(decl) => decl.name == owner,
                Item::Enum(decl) => decl.name == owner,
                _ => false,
            })
        };
        for item in &module.items {
            let Item::Methods(block) = item else { continue };
            let Some(owner) = block_owner(&block.target) else { continue };
            if is_primitive_type_name(&owner) || declares(&owner) {
                continue;
            }
            for method in block.methods.iter().filter(|method| !is_qualified(method)) {
                let Some(symbol) = method_symbol(qualifier, block, method) else { continue };
                self.extensions.entry((owner.clone(), method.name.clone())).or_insert(method);
                self.added_methods.entry(format!("{owner}::{}", method.name)).or_insert(symbol);
            }
        }
    }

    fn collect_module(&mut self, module: &'a Module, qualifier: &str) {
        let key = |name: &str| if qualifier.is_empty() { name.to_string() } else { format!("{qualifier}::{name}") };
        self.consts.extend(module_constants(module).map(|(name, decl)| (key(&name), &decl.value)));
        for item in &module.items {
            match item {
                Item::Enum(decl) => {
                    self.enums.insert(key(&decl.name), decl);
                }
                Item::Struct(decl) => {
                    self.structs.insert(key(&decl.name), decl);
                }
                // Only top-level functions — needed so `iter fn` call-site
                // lowering can look up the callee's own declared parameters
                // and body to outline it (task 6). Methods/associated
                // functions never need this lookup (only free functions can
                // be `iter fn`, per the grammar), so they are deliberately
                // not indexed here.
                Item::Fn(decl) => {
                    self.functions.insert(key(&decl.name), decl);
                }
                _ => {}
            }
            let (owner, methods) = match item {
                Item::Fn(decl) => {
                    self.own_symbols.insert(decl.name.clone());
                    if decl.is_pub && decl.extern_abi.is_some() {
                        self.exported_symbols.insert(decl.name.clone());
                    }
                    continue;
                }
                Item::Struct(decl) => (decl.name.clone(), &decl.methods),
                Item::Enum(decl) => (decl.name.clone(), &decl.methods),
                Item::Methods(block) => match block_owner(&block.target) {
                    Some(owner) => (owner, &block.methods),
                    None => continue,
                },
                _ => continue,
            };
            for method in methods {
                if !is_primitive_type_name(&owner) {
                    self.own_symbols.insert(format!("{owner}::{}", method.name));
                }
            }
            if let Item::Methods(block) = item {
                match block.target {
                    Ty::Slice(..) => self.slice_generics = &block.generics,
                    Ty::Array(..) => self.array_generics = &block.generics,
                    _ => {}
                }
                for method in &block.methods {
                    self.extensions.insert((key(&owner), method.name.clone()), method);
                }
            }
        }
    }

    /// Whether values of `ty` are copied rather than moved: the one predicate
    /// in `paco_types`, against this module's derived-`Copy` set.
    fn is_copy(&self, ty: &Type) -> bool {
        // A borrow is an address that nothing drops, so reading one never needs
        // to clear its place. The borrow checker is what makes a `&mut` move.
        if matches!(ty, Type::Borrow { .. }) {
            return true;
        }
        // An array is read where it is, like a struct: `Copy` here means that a
        // method taking `&self` receives the value itself.
        !matches!(ty, Type::Array(_)) && paco_types::is_copy(ty, &self.copy_types)
    }

    /// Whether `ty` is a user type that derives `Copy`, which `is_copy` leaves out.
    fn derives_copy(&self, ty: &Type) -> bool {
        match ty {
            Type::Struct(name, _) => self.structs.get(name).is_some_and(|decl| decl.is_copy()),
            Type::Enum(name, _) => {
                self.enums.get(name).is_some_and(|decl| paco_syntax::ast::has_derive(&decl.attrs, "Copy"))
            }
            _ => false,
        }
    }

    pub fn with_own_qualifier(mut self, qualifier: &str) -> Self {
        self.own_qualifier = qualifier.to_string();
        self
    }

    pub fn set_impls(&mut self, impls: std::sync::Arc<ImplTable<'a>>) {
        self.impls = Some(impls);
    }

    pub fn impls(&self) -> Option<&ImplTable<'a>> {
        self.impls.as_deref()
    }

    pub fn shared_impls(&self) -> Option<std::sync::Arc<ImplTable<'a>>> {
        self.impls.clone()
    }

    pub fn with_global_symbols(mut self, symbols: HashMap<String, String>) -> Self {
        self.global_symbols = symbols;
        self
    }

    fn symbol(&self, name: &str) -> String {
        if self.exported_symbols.contains(name) {
            return name.to_string();
        }
        if !self.own_qualifier.is_empty() && self.own_symbols.contains(name) {
            return format!("{}::{name}", self.own_qualifier);
        }
        if let Some(mapped) = self.imported_symbols.get(name).or_else(|| self.added_methods.get(name)) {
            return mapped.clone();
        }
        if let Some(mapped) = self.global_symbols.get(name) {
            return mapped.clone();
        }
        name.to_string()
    }

    fn collect_pub_items(&mut self, module: &'a Module, qualifier: &str) {
        let key = |name: &str| if qualifier.is_empty() { name.to_string() } else { format!("{qualifier}::{name}") };
        for item in &module.items {
            match item {
                // Also by bare name, as `paco-types` and the layout table do:
                // a field typed inside its own module (`kind: ErrorKind`)
                // keeps that name when another module reads it.
                Item::Enum(decl) if decl.is_pub => {
                    self.enums.entry(key(&decl.name)).or_insert(decl);
                    self.enums.entry(decl.name.clone()).or_insert(decl);
                }
                Item::Struct(decl) if decl.is_pub => {
                    self.structs.entry(key(&decl.name)).or_insert(decl);
                    self.structs.entry(decl.name.clone()).or_insert(decl);
                }
                Item::Fn(decl) if decl.is_pub => {
                    self.functions.entry(key(&decl.name)).or_insert(decl);
                }
                Item::Methods(block) if matches!(block.target, Ty::Slice(..) | Ty::Array(..)) => {
                    let owner = if matches!(block.target, Ty::Slice(..)) {
                        self.slice_generics = &block.generics;
                        paco_types::SLICE_TYPE_NAME
                    } else {
                        self.array_generics = &block.generics;
                        paco_types::ARRAY_TYPE_NAME
                    };
                    for method in &block.methods {
                        self.extensions.entry((owner.to_string(), method.name.clone())).or_insert(method);
                    }
                }
                Item::Methods(block) => {
                    if let Ty::Path(path, _) | Ty::Generic { path, .. } = &block.target
                        && let [name] = path.as_slice()
                    {
                        let name = primitive_owner(name);
                        for method in &block.methods {
                            self.extensions.entry((key(name), method.name.clone())).or_insert(method);
                            self.extensions.entry((name.to_string(), method.name.clone())).or_insert(method);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    /// The generic parameters a struct or enum declares.
    pub fn owner_generics(&self, type_name: &str) -> &'a [GenericParam] {
        if let Some(decl) = self.structs.get(type_name) {
            return &decl.generics;
        }
        if let Some(decl) = self.enums.get(type_name) {
            return &decl.generics;
        }
        if type_name == paco_types::SLICE_TYPE_NAME {
            return self.slice_generics;
        }
        if type_name == paco_types::ARRAY_TYPE_NAME {
            return self.array_generics;
        }
        &[]
    }

    pub fn function(&self, name: &str) -> Option<&'a FnDecl> {
        self.functions.get(name).copied()
    }

    /// Resolves an AST field type to a MIR `Type`. `generics` (the
    /// enclosing struct/enum's own declared type parameter names) is
    /// checked first, producing a `Type::Generic` template marker instead
    /// of falling through to `Type::Unknown` — needed so
    /// `enum_variant_field_ty` can substitute a generic enum's
    /// pattern-bound field type with the scrutinee's own concrete type
    /// arguments.
    fn resolve_ty_identity_with_generics(&self, ty: &Ty, generics: &[String]) -> Type {
        match ty {
            // `T`, or `I::Item`, which `instantiated` resolves.
            Ty::Path(path, _) if generics.contains(&path[0]) => Type::Generic(path.join("::")),
            Ty::Path(path, _) if path.len() == 1 && primitive_named(&path[0]).is_some() => {
                primitive_named(&path[0]).unwrap_or(Type::Unknown)
            }
            Ty::Path(path, _) if path.len() == 1 => match path[0].as_str() {
                // Prelude structs (RFC 0013, the prelude) with no source `Item::Struct`
                // declaration (`paco-types::register_prelude` registers
                // these for type-checking; this registry only walks the
                // AST, so it never sees that registration) — needed so a
                // pattern binding an enum variant field of one of these
                // types (e.g. `Result::Err(e)` where `e: RecvError`)
                // resolves to a real type instead of `Type::Unknown`.
                name @ ("Sender" | "Receiver" | "JoinHandle" | "Arc" | "Generator" | "LendingGenerator") => {
                    Type::Struct(name.to_string(), vec![Type::Unknown])
                }
                name @ ("SendError" | "RecvError" | "TcpListener" | "TcpStream" | "TaskPanic") => {
                    Type::Struct(name.to_string(), Vec::new())
                }
                name if self.structs.contains_key(name) => Type::Struct(name.to_string(), Vec::new()),
                name if self.enums.contains_key(name) => Type::Enum(name.to_string(), Vec::new()),
                _ => Type::Unknown,
            },
            // A type from another module, written `module::Type`; the
            // registry indexes imported public types under that qualified
            // name.
            Ty::Path(path, _) => {
                let key = path.join("::");
                if self.structs.contains_key(&key) {
                    Type::Struct(key, Vec::new())
                } else if self.enums.contains_key(&key) {
                    Type::Enum(key, Vec::new())
                } else if let Some(name) = path.last() {
                    if self.structs.contains_key(name) {
                        Type::Struct(name.clone(), Vec::new())
                    } else if self.enums.contains_key(name) {
                        Type::Enum(name.clone(), Vec::new())
                    } else {
                        Type::Unknown
                    }
                } else {
                    Type::Unknown
                }
            }
            Ty::Slice(inner, _) => Type::Slice(Box::new(self.resolve_ty_identity_with_generics(inner, generics))),
            Ty::Array(args, _) => Type::array(
                self.resolve_ty_identity_with_generics(&args[0], generics),
                paco_types::written_len(&args[1], generics),
            ),
            Ty::Borrow { ty, .. } if matches!(ty.as_ref(), Ty::Dyn { .. }) => paco_types::dyn_pair(),
            Ty::Borrow { mutable, ty, .. } => {
                Type::Borrow { mutable: *mutable, ty: Box::new(self.resolve_ty_identity_with_generics(ty, generics)) }
            }
            Ty::Tuple(items, _) if items.is_empty() => Type::Unit,
            Ty::Tuple(items, _) => {
                Type::Tuple(items.iter().map(|item| self.resolve_ty_identity_with_generics(item, generics)).collect())
            }
            Ty::Generic { path, args, .. } => {
                let key = path.join("::");
                let params: Vec<&GenericParam> =
                    self.owner_generics(&key).iter().filter(|param| param.takes_argument()).collect();
                if params.is_empty() {
                    if crate::type_layout::is_builtin_handle(&key) && !self.structs.contains_key(&key) {
                        if let [Ty::Dyn { .. }] = args.as_slice() {
                            return Type::Struct(paco_types::dyn_owner_name(&key), Vec::new());
                        }
                        return Type::Struct(
                            key,
                            args.iter().map(|arg| self.resolve_ty_identity_with_generics(arg, generics)).collect(),
                        );
                    }
                    return Type::Unknown;
                }
                let mut out = Vec::new();
                for (index, param) in params.iter().enumerate() {
                    out.push(match param.kind {
                        GenericParamKind::ConstPack(_) => match args.get(index..).unwrap_or(&[]) {
                            [Ty::Expand(name, _)] if generics.contains(name) => Type::Generic(name.clone()),
                            rest => Type::Pack(rest.iter().map(|arg| dimension_identity(arg, generics)).collect()),
                        },
                        GenericParamKind::Const(_) | GenericParamKind::Dim => {
                            args.get(index).map_or(Type::Unknown, |arg| dimension_identity(arg, generics))
                        }
                        _ => args
                            .get(index)
                            .map_or(Type::Unknown, |arg| self.resolve_ty_identity_with_generics(arg, generics)),
                    });
                }
                if self.structs.contains_key(&key) { Type::Struct(key, out) } else { Type::Enum(key, out) }
            }
            Ty::Fn { params, return_ty, extern_abi, is_unsafe, is_move, .. } => Type::Fn(
                params.iter().map(|param| self.resolve_ty_identity_with_generics(param, generics)).collect(),
                Box::new(
                    return_ty.as_ref().map_or(Type::Unit, |ret| self.resolve_ty_identity_with_generics(ret, generics)),
                ),
                extern_abi.clone(),
                *is_unsafe,
                *is_move,
            ),
            _ => Type::Unknown,
        }
    }

    /// The type of a field of `owner` for the type arguments in `bound`.
    fn instantiated(&self, owner: &str, template: &Type, bound: HashMap<String, Type>) -> Type {
        match &self.impls {
            Some(impls) => impls.field_type(owner, template, bound),
            None => paco_types::substitute_generics(template, &bound),
        }
    }

    fn enum_variant_field_ty(&self, enum_name: &str, type_args: &[Type], variant_name: &str, index: usize) -> Type {
        let Some(decl) = self.enums.get(enum_name) else {
            return Type::Unknown;
        };
        let Some(variant) = decl.variants.iter().find(|variant| variant.name == variant_name) else {
            return Type::Unknown;
        };
        let Some(ty) = variant.fields.types().get(index).copied() else {
            return Type::Unknown;
        };
        let template = self.resolve_ty_identity_with_generics(ty, &generic_names(&decl.generics));
        if decl.generics.is_empty() || type_args.is_empty() {
            return template;
        }
        let substitutions: HashMap<String, Type> =
            generic_names(&decl.generics).into_iter().zip(type_args.iter().cloned()).collect();
        self.instantiated(enum_name, &template, substitutions)
    }

    fn struct_field_ty(&self, struct_name: &str, type_args: &[Type], field_name: &str) -> Type {
        let Some(decl) = self.structs.get(struct_name) else {
            return Type::Unknown;
        };
        let Some(field) = decl.fields.iter().find(|field| field.name == field_name) else {
            return Type::Unknown;
        };
        let template = self.resolve_ty_identity_with_generics(&field.ty, &generic_names(&decl.generics));
        if decl.generics.is_empty() || type_args.is_empty() {
            return template;
        }
        let substitutions: HashMap<String, Type> =
            generic_names(&decl.generics).into_iter().zip(type_args.iter().cloned()).collect();
        self.instantiated(struct_name, &template, substitutions)
    }

    fn struct_field_order(&self, struct_name: &str) -> Option<Vec<&str>> {
        Some(self.structs.get(struct_name)?.fields.iter().map(|field| field.name.as_str()).collect())
    }

    /// The names of a variant's fields, in declaration order.
    fn variant_field_order(&self, enum_name: &str, variant_name: &str) -> Vec<&str> {
        let variants = self.enums.get(enum_name).map_or(&[][..], |decl| &decl.variants);
        variants
            .iter()
            .find(|variant| variant.name == variant_name)
            .map_or(Vec::new(), |variant| variant.fields.names())
    }

    /// The fields a variant pattern looks into, by payload index. A named
    /// field the pattern leaves out (`..`) is not looked at.
    fn variant_pattern_fields<'p>(
        &self,
        pattern: &'p Pat,
        enum_name: &str,
    ) -> Option<(&'p str, Vec<(usize, &'p Pat)>)> {
        match pattern {
            Pat::Enum { path, fields, .. } => Some((path.last()?, fields.iter().enumerate().collect())),
            Pat::Struct { path, fields, .. } => {
                let variant = path.last()?;
                let order = self.variant_field_order(enum_name, variant);
                let index = |name: &str| order.iter().position(|field| *field == name);
                let fields = fields.iter().map(|(name, pattern)| Some((index(name)?, pattern)));
                Some((variant, fields.collect::<Option<_>>()?))
            }
            _ => None,
        }
    }

    fn variant_index(&self, enum_name: &str, variant_name: &str) -> Option<usize> {
        self.enums.get(enum_name)?.variants.iter().position(|variant| variant.name == variant_name)
    }

    fn find_enum_by_variant(&self, variant_name: &str) -> Option<&str> {
        self.enums
            .iter()
            .filter(|(_, decl)| decl.variants.iter().any(|variant| variant.name == variant_name))
            .min_by_key(|(name, _)| name.contains("::"))
            .map(|(name, _)| name.as_str())
    }

    /// A struct/enum's own method by name, alongside the enclosing type's
    /// own declared generic parameter names — the two pieces
    /// `paco-driver`'s instantiation worklist needs to build a
    /// substitution map and re-lower the method for one concrete
    /// instantiation (`generic-function-codegen`).
    pub fn find_method_decl(&self, type_name: &str, method_name: &str) -> Option<(&'a FnDecl, Vec<String>)> {
        if let Some(decl) = self.structs.get(type_name)
            && let Some(method) = decl.methods.iter().find(|method| method.name == method_name)
        {
            return Some((method, generic_names(&decl.generics)));
        }
        if let Some(decl) = self.enums.get(type_name)
            && let Some(method) = decl.methods.iter().find(|method| method.name == method_name)
        {
            return Some((method, generic_names(&decl.generics)));
        }
        let method = self.extensions.get(&(type_name.to_string(), method_name.to_string()))?;
        Some((method, generic_names(self.owner_generics(type_name))))
    }
}

/// Tracks concrete `(method, type args)` instantiations a generic
/// struct/enum method's call sites discover they need while lowering —
/// `generic-function-codegen`'s equivalent of `TypeLayouts::struct_info`/
/// `enum_info`'s own lazy, cache-on-demand layout instantiation, but for a
/// method's compiled *body* instead of a type's data layout. Shared via
/// `&InstantiationRegistry` (interior mutability, mirroring
/// `TypeLayouts`'s own `RefCell`-backed caches) so any `Lowerer`, for any
/// module being lowered, can record a new instantiation without needing
/// `&mut` access threaded through the whole lowering call stack.
#[derive(Default)]
pub struct InstantiationRegistry {
    seen: std::cell::RefCell<std::collections::HashSet<(String, Vec<Type>)>>,
    pending: std::cell::RefCell<std::collections::VecDeque<(String, Vec<Type>)>>,
    max_instantiations: std::cell::Cell<usize>,
    comptime_values: std::cell::RefCell<HashMap<ComptimeKey, ComptimeValue>>,
    comptime_sites: std::cell::RefCell<Vec<ComptimeSite>>,
    misaligned: std::cell::RefCell<Vec<Diagnostic>>,
    /// Every instance asked for since the last [`Self::take_requests`].
    requests: std::cell::RefCell<Vec<(String, Vec<Type>)>>,
}

/// A `comptime` block lowering outlined into the body `name`, to be
/// evaluated before the program is compiled.
#[derive(Clone, Debug)]
pub struct ComptimeSite {
    pub name: String,
    pub key: ComptimeKey,
    pub span: Span,
    pub ty: Type,
}

pub const DEFAULT_MAX_INSTANTIATIONS_PER_METHOD: usize = 4096;

impl InstantiationRegistry {
    pub fn new() -> Self {
        let registry = Self::default();
        registry.max_instantiations.set(DEFAULT_MAX_INSTANTIATIONS_PER_METHOD);
        registry
    }

    pub fn with_max_instantiations(self, max: usize) -> Self {
        self.max_instantiations.set(max);
        self
    }

    /// Records `(method_name, type_args)` as an instantiation a call site
    /// needs (a no-op for a non-generic method, `type_args` empty — the
    /// common case, keeping every existing non-generic call site's
    /// `CallTarget` name unchanged), and returns the symbol name the call
    /// site's own `CallTarget` should use.
    pub fn record(&self, method_name: &str, type_args: &[Type]) -> String {
        if type_args.is_empty() {
            return method_name.to_string();
        }
        let key = (method_name.to_string(), type_args.to_vec());
        let mangled = mangled_name(method_name, type_args);
        self.requests.borrow_mut().push(key.clone());
        let is_new = self.seen.borrow_mut().insert(key.clone());
        if is_new {
            let count = self.seen.borrow().iter().filter(|(name, _)| name == method_name).count();
            if count >= self.max_instantiations.get() {
                panic!(
                    "generic method `{method_name}` exceeded the instantiation cap ({} distinct sets of \
                     type arguments) while instantiating it with {type_args:?}; this usually means a type \
                     parameter is unexpectedly unbounded (e.g. unbounded recursive generic construction), \
                     not that `{method_name}` legitimately needs this many instantiations",
                    self.max_instantiations.get()
                );
            }
            self.pending.borrow_mut().push_back(key);
        }
        mangled
    }

    /// The instances asked for since the last call, each as often as it was.
    pub fn take_requests(&self) -> Vec<(String, Vec<Type>)> {
        std::mem::take(&mut *self.requests.borrow_mut())
    }

    /// The symbol of `method_name` instantiated with `type_args`, queued
    /// for lowering when it is new.
    pub fn request(&self, method_name: &str, type_args: &[Type]) -> String {
        self.record(method_name, type_args)
    }

    /// Makes lowering embed `values` in place of the `comptime` blocks they
    /// were computed for.
    pub fn set_comptime_values(&self, values: HashMap<ComptimeKey, ComptimeValue>) {
        *self.comptime_values.borrow_mut() = values;
    }

    fn comptime_value(&self, key: &ComptimeKey) -> Option<ComptimeValue> {
        self.comptime_values.borrow().get(key).cloned()
    }

    fn record_comptime_site(&self, site: ComptimeSite) {
        self.comptime_sites.borrow_mut().push(site);
    }

    /// A `PACO-E0374` for each method receiver that lowering found to borrow a
    /// field of a packed struct, since the last call.
    pub fn take_misaligned(&self) -> Vec<Diagnostic> {
        std::mem::take(&mut *self.misaligned.borrow_mut())
    }

    pub fn has_comptime_sites(&self) -> bool {
        !self.comptime_sites.borrow().is_empty()
    }

    /// Every `comptime` block outlined since the last call.
    pub fn take_comptime_sites(&self) -> Vec<ComptimeSite> {
        std::mem::take(&mut *self.comptime_sites.borrow_mut())
    }

    /// Drains every instantiation recorded since the last drain — the
    /// worklist `paco-driver::build_file` repeatedly consumes until empty
    /// (a newly-lowered body may itself record further instantiations).
    pub fn drain_pending(&self) -> Vec<(String, Vec<Type>)> {
        self.pending.borrow_mut().drain(..).collect()
    }
}

fn substitutions_key(substitutions: &HashMap<String, Type>) -> String {
    let mut pairs: Vec<String> = substitutions.iter().map(|(name, ty)| format!("{name}={}", mangle_type(ty))).collect();
    pairs.sort();
    pairs.join(",")
}

/// `{method_name}::{mangled type args}` — e.g. `Vec::push::i64` — the
/// shared naming convention both the instantiation worklist (naming a
/// freshly-lowered `Body`) and call-site lowering (naming a `CallTarget`)
/// use, so they always agree without direct coordination.
pub fn mangled_name(method_name: &str, type_args: &[Type]) -> String {
    if type_args.is_empty() {
        return method_name.to_string();
    }
    let parts: Vec<String> = type_args.iter().map(mangle_type).collect();
    format!("{method_name}::{}", parts.join("_"))
}

/// Every symbol a module declares, keyed by its bare name: `Type::method`
/// for a method and `name` for a free function. Used as a fallback when a
/// generic body declared in another module (the prelude, or an imported
/// helper) is instantiated with one of this module's types.
fn collect_symbols(module: &Module, prefix: &str) -> HashMap<String, String> {
    let qualifies = |name: &str| if prefix.is_empty() { name.to_string() } else { format!("{prefix}::{name}") };
    let mut symbols = HashMap::new();
    let mut record = |name: String| {
        symbols.entry(name.clone()).or_insert_with(|| qualifies(&name));
    };
    for item in &module.items {
        match item {
            Item::Fn(decl) if !(decl.is_pub && decl.extern_abi.is_some()) => {
                record(decl.name.clone());
            }
            Item::Struct(decl) => {
                for method in &decl.methods {
                    record(format!("{}::{}", decl.name, method.name));
                }
            }
            Item::Enum(decl) => {
                for method in &decl.methods {
                    record(format!("{}::{}", decl.name, method.name));
                }
            }
            Item::Methods(block) => {
                if let Some(owner) = block_owner(&block.target)
                    && !is_primitive_type_name(&owner)
                {
                    for method in &block.methods {
                        record(format!("{owner}::{}", method.name));
                    }
                }
            }
            _ => {}
        }
    }
    symbols
}

/// The symbols that a generic body reaches by a type's bare name, whichever
/// module declares the type: no two types of a program share a name. `entry` is
/// the entry module and `others` the rest, each with its symbols' prefix.
pub fn program_symbols<'m>(
    entry: (&'m Module, &'m str),
    others: impl IntoIterator<Item = (&'m Module, &'m str)>,
) -> HashMap<String, String> {
    let mut symbols = HashMap::new();
    for (module, prefix) in std::iter::once(entry).chain(others) {
        for (name, symbol) in collect_symbols(module, prefix) {
            // A function's name is its module's alone: a builtin that another
            // module calls may have the same one.
            if name.contains("::") {
                symbols.entry(name).or_insert(symbol);
            }
        }
    }
    symbols
}

fn mangle_type(ty: &Type) -> String {
    match ty {
        Type::Int(width) => match width {
            IntWidth::I8 => "i8",
            IntWidth::I16 => "i16",
            IntWidth::I32 => "i32",
            IntWidth::I64 => "i64",
            IntWidth::U8 => "u8",
            IntWidth::U16 => "u16",
            IntWidth::U32 => "u32",
            IntWidth::U64 => "u64",
        }
        .to_string(),
        Type::Float(width) => width.name().to_string(),
        Type::Bool => "bool".to_string(),
        Type::Char => "char".to_string(),
        Type::String => "string".to_string(),
        Type::Unit => "unit".to_string(),
        Type::Struct(name, args) | Type::Enum(name, args) => {
            if args.is_empty() {
                name.clone()
            } else {
                format!("{name}_{}", args.iter().map(mangle_type).collect::<Vec<_>>().join("_"))
            }
        }
        Type::Slice(elem) => format!("slice_{}", mangle_type(elem)),
        Type::Array(args) => format!("array_{}_{}", mangle_type(&args[0]), mangle_type(&args[1])),
        Type::Tuple(items) => format!("tuple_{}", items.iter().map(mangle_type).collect::<Vec<_>>().join("_")),
        Type::Borrow { mutable, ty } => format!("{}_{}", if *mutable { "refmut" } else { "ref" }, mangle_type(ty)),
        Type::RawPointer { mutable, ty } => format!("{}_{}", if *mutable { "ptrmut" } else { "ptr" }, mangle_type(ty)),
        Type::Dyn(name) => format!("dyn_{name}"),
        Type::Generic(name) => format!("generic_{name}"),
        Type::Dim(paco_types::Dim::Dyn) => "dyn".to_string(),
        Type::Dim(paco_types::Dim::Const(expr)) => match expr.as_lit() {
            Some(value) => format!("d{value}"),
            None => format!("dexpr{}", expr.normal_form().replace(' ', "")),
        },
        Type::Pack(items) => {
            format!("pack{}_{}", items.len(), items.iter().map(mangle_type).collect::<Vec<_>>().join("_"))
        }
        _ => "unknown".to_string(),
    }
}

fn word(value: i64) -> Operand {
    Operand::Constant(Constant::Int(value, IntWidth::I64))
}

/// What one arm of a `select` waits for, evaluated.
enum SelectWait {
    Channel(SelectChannel),
    /// The limit in nanoseconds.
    Timeout(Operand),
}

struct SelectChannel {
    handle: Local,
    /// Where a received value goes, or the value offered.
    value: Local,
    address: Local,
    sends: bool,
}

struct LoopTargets {
    break_target: BasicBlockId,
    continue_target: BasicBlockId,
    scope_depth: usize,
    /// Where a `break` leaves the value of a `loop`.
    result: Option<Local>,
}

fn placeholder_block() -> BasicBlock {
    BasicBlock { statements: Vec::new(), terminator: Terminator::Unreachable }
}

/// A process-unique name for a `spawn`/`iter fn` thunk's outlined
/// top-level function. A single `AtomicU32` (not a per-module counter
/// threaded through `lower_function`'s signature) is sufficient: this
/// compiler runs one compilation per process, and thunk names only need
/// to be unique within it, never stable or reproducible across builds.
fn fresh_thunk_name(kind: &str) -> String {
    static NEXT: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);
    let id = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    format!("__paco_{kind}_thunk_{id}")
}

/// A step that undoes a pattern's bindings.
enum GiveBack {
    /// Moves `local` back into `place`.
    Value { place: Place, local: Local },
    /// Takes the steps of the alternative `choice` holds.
    Chosen { choice: Local, alternatives: Vec<Vec<GiveBack>> },
}

struct Lowerer<'a> {
    typed: &'a TypedModule<'a>,
    registry: &'a TypeRegistry<'a>,
    drops: &'a DropPlan<'a>,
    expected_return: Type,
    profile: Profile,
    /// The current instantiation's generic-parameter bindings (e.g. `T` ->
    /// `Type::Int(I64)`), applied to every type `type_of`/`type_of_param`/
    /// `type_of_fn_return` reads from `typed` — empty for a non-generic
    /// function, matching pre-`generic-function-codegen` behavior exactly.
    substitutions: &'a HashMap<String, Type>,
    /// Shared across every `Lowerer` lowering any function in the same
    /// compiled program — records a generic method call site's own
    /// concrete instantiation for `paco-driver`'s worklist to lower later.
    instantiations: &'a InstantiationRegistry,
    /// Struct/enum field layouts for any aggregate type crossing the
    /// `paco-runtime-ffi` boundary (channel elements, spawn/`spawn_blocking`
    /// results, join payloads, generator yields) — the same source
    /// `paco-codegen-cranelift` already uses for struct field offsets.
    layouts: &'a TypeLayouts<'a>,
    locals: Vec<LocalDecl>,
    blocks: Vec<BasicBlock>,
    current: BasicBlockId,
    /// The unreachable block that follows a diverging call; nothing
    /// evaluated there is ever observed.
    dead: Option<BasicBlockId>,
    statements: Vec<Statement>,
    span: Span,
    spans: Vec<BlockSpans>,
    statement_spans: Vec<Span>,
    scopes: Vec<HashMap<LocalId, Local>>,
    /// The enclosing function's locals, in the closure body being lowered.
    captured: HashMap<LocalId, Captured>,
    /// Locals bound in each entry of `scopes`, in binding order.
    scope_locals: Vec<Vec<Local>>,
    /// The locals without a name that may own something, made by the statement
    /// that each entry of `scopes` is at, in the order made.
    temporaries: Vec<Vec<Local>>,
    loops: Vec<LoopTargets>,
    /// Top-level bodies outlined while lowering (`spawn`/`iter fn` thunks —
    /// task 4/6), collected alongside the function's own `Body` so the
    /// caller can declare and define them too. Only ever appended to on
    /// the *outermost* `Lowerer` for a source function — an outlined
    /// thunk's own nested `Lowerer` (built in `outline_thunk`) never itself
    /// outlines further (nothing in this change nests `spawn` inside
    /// `spawn`'s own operand at the MIR level any differently — it would
    /// just recurse, which is fine, but its own `outlined` list is merged
    /// into the outer one explicitly, never silently dropped).
    outlined: Vec<(String, Body)>,
    /// Lowering a body only compile-time evaluation runs (a `comptime fn`
    /// or an outlined `comptime` block): nested `comptime` blocks run in
    /// place.
    in_comptime: bool,
    /// The run-time value of each dimension name read so far.
    atom_values: HashMap<String, Operand>,
    /// A `spawn f(args)` thunk's arguments (and a `spawn recv.m(args)`
    /// thunk's receiver), already evaluated by the spawner and loaded from
    /// the captures buffer, keyed by the expression.
    evaluated: NodeMap<Local>,
    /// Raw source text for a call to any of `stdlib::test`'s
    /// `#[builtin(assert)]`-family functions' own argument sub-expressions
    /// (`unit-testing`'s design.md), keyed by that sub-expression's own
    /// `Span` — empty for every lowering path that never populates it
    /// (`paco-driver` is the only caller that does).
    source_text: &'a HashMap<Span, String>,
    /// The place a compound assignment's target already evaluated to, keyed
    /// by the copy of the target that reads it, so `v[next()] += 1` calls
    /// `next` once.
    evaluated_places: NodeMap<Place>,
    /// The coerced expression being lowered as its own `&T`, before the
    /// vtable is attached.
    uncoerced: Option<NodeId>,
    /// The type of each receiver and field base being lowered as the value in
    /// an `Rc`; `evaluated_places` has the borrow of that value.
    seen_through: NodeMap<Type>,
    /// The expression being lowered as the `Box` it is, not as what it holds.
    unopened: Option<NodeId>,
    /// Which alternative each or-pattern matched, by its first alternative.
    or_choices: NodeMap<Local>,
    /// Set while binding an arm with a guard: how to return what the pattern
    /// moved out of the scrutinee if the guard rejects the arm.
    give_backs: Option<Vec<GiveBack>>,
}

/// Whether `statement` binds the hidden cursor of a `for`.
fn is_for_cursor(statement: &Stmt) -> bool {
    matches!(statement, Stmt::Let(LetStmt { pattern: Pat::Ident(name, _), .. }) if name.starts_with(FOR_CURSOR_PREFIX))
}

impl<'a> Lowerer<'a> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        typed: &'a TypedModule<'a>,
        registry: &'a TypeRegistry<'a>,
        drops: &'a DropPlan<'a>,
        expected_return: Type,
        profile: Profile,
        substitutions: &'a HashMap<String, Type>,
        instantiations: &'a InstantiationRegistry,
        layouts: &'a TypeLayouts<'a>,
        source_text: &'a HashMap<Span, String>,
    ) -> Self {
        Self {
            typed,
            registry,
            drops,
            expected_return,
            profile,
            substitutions,
            instantiations,
            layouts,
            locals: Vec::new(),
            blocks: vec![placeholder_block()],
            current: BasicBlockId(0),
            dead: None,
            statements: Vec::new(),
            span: Span::new_root(0, 0),
            spans: vec![BlockSpans::default()],
            statement_spans: Vec::new(),
            scopes: vec![HashMap::new()],
            captured: HashMap::new(),
            scope_locals: vec![Vec::new()],
            temporaries: vec![Vec::new()],
            loops: Vec::new(),
            outlined: Vec::new(),
            in_comptime: false,
            atom_values: HashMap::new(),
            evaluated: NodeMap::new(),
            source_text,
            evaluated_places: NodeMap::new(),
            uncoerced: None,
            seen_through: NodeMap::new(),
            unopened: None,
            or_choices: NodeMap::new(),
            give_backs: None,
        }
    }

    /// A lowerer for a body outlined from this one, which returns `ret`.
    fn outlined_lowerer(&self, ret: Type) -> Self {
        Self::new(
            self.typed,
            self.registry,
            self.drops,
            ret,
            self.profile,
            self.substitutions,
            self.instantiations,
            self.layouts,
            self.source_text,
        )
    }

    fn push_scope(&mut self) {
        self.scopes.push(HashMap::new());
        self.scope_locals.push(Vec::new());
        self.temporaries.push(Vec::new());
    }

    fn pop_scope(&mut self) -> HashMap<LocalId, Local> {
        self.scope_locals.pop();
        self.temporaries.pop();
        self.scopes.pop().expect("scope stack is never empty")
    }

    /// Drops scopes `depth..`, innermost first: the temporaries of the
    /// statement that each is at, which may borrow its locals, and then the
    /// locals bound in it, both in reverse order. `result` leaves with its
    /// value. Codegen skips locals that no longer own one.
    fn drop_scopes_from(&mut self, depth: usize, result: &Operand) {
        let result = owned_local(result);
        for scope in (depth..self.scopes.len()).rev() {
            let temporaries = self.temporaries[scope].clone();
            temporaries
                .into_iter()
                .rev()
                .filter(|&local| Some(local) != result)
                .for_each(|local| self.drop_local(local));
            let bound = self.scope_locals[scope].clone();
            bound.into_iter().rev().for_each(|local| self.drop_local(local));
        }
    }

    fn drop_local(&mut self, local: Local) {
        if !self.is_copy(&self.locals[local.0 as usize].ty) && self.locals[local.0 as usize].ty != Type::Unit {
            self.push(Statement::Drop(Place::Local(local)));
        }
    }

    /// Reads a place-valued result into a fresh temporary so the locals it
    /// was read from can be dropped before the result is consumed. A local
    /// that copies needs none: dropping never changes it.
    fn detach(&mut self, operand: Operand, ty: Type) -> Operand {
        match operand {
            Operand::Copy(place) if self.is_copy(&ty) && !matches!(place, Place::Local(_)) => {
                self.freeze(Operand::Copy(place), &ty)
            }
            Operand::Move(_) | Operand::Copy(_) if !self.is_copy(&ty) && ty != Type::Unit => {
                let temp = self.declare_local(None, ty, false);
                self.push(Statement::Assign(Place::Local(temp), Rvalue::Use(operand)));
                Operand::Move(Place::Local(temp))
            }
            other => other,
        }
    }

    fn is_copy(&self, ty: &Type) -> bool {
        self.registry.is_copy(ty)
    }

    /// What `Rvalue::Discriminant` gives for `variant` of the enum `ty`, or
    /// of the enum `ty` borrows.
    fn variant_tag(&self, ty: &Type, variant: &str) -> i64 {
        let Type::Enum(name, args) = strip_borrow(ty) else { panic!("`{}` is not an enum", ty.name()) };
        self.layouts.enum_variant_index(name, args, variant) as i64
    }

    fn declare_local(&mut self, name: Option<String>, ty: Type, mutable: bool) -> Local {
        if let Some(param) = unresolved_generic(&ty, self.registry) {
            panic!(
                "type parameter `{param}` reached MIR unresolved, in the type `{}` of local `{}`: \
                 the type checker must settle it or report it",
                ty.name(),
                name.as_deref().unwrap_or("_")
            );
        }
        let local = Local(self.locals.len() as u32);
        if name.is_none() && ty != Type::Unit && !self.is_copy(&ty) {
            self.temporaries.last_mut().expect("lowering a body always has a scope open").push(local);
        }
        self.locals.push(LocalDecl { name, ty, mutable });
        local
    }

    fn bind(&mut self, id: LocalId, local: Local) {
        self.scopes.last_mut().expect("lowering a body always has a scope open").insert(id, local);
        self.scope_locals.last_mut().expect("lowering a body always has a scope open").push(local);
        if !self.typed.atoms_of(id).is_empty() {
            self.bind_atoms(id, local);
        }
    }

    fn binding_id(&self, pattern: &Pat) -> LocalId {
        self.typed.locals().pat(pattern).unwrap_or_else(|| panic!("pattern binds no local: {pattern:?}"))
    }

    fn resolve(&self, id: LocalId) -> Option<Captured> {
        let local = self.scopes.iter().rev().find_map(|scope| scope.get(&id).copied());
        match local {
            Some(local) => {
                let LocalDecl { name, ty, .. } = self.locals[local.0 as usize].clone();
                Some(Captured { place: Place::Local(local), ty, name })
            }
            None => self.captured.get(&id).cloned(),
        }
    }

    fn try_resolve(&self, expr: &Expr) -> Option<Captured> {
        self.resolve(self.typed.locals().expr(expr)?)
    }

    fn lower_const_generic(&mut self, name: &str) -> Option<Operand> {
        let invalid = |ty: &Type| match ty {
            Type::Dim(paco_types::Dim::Const(expr)) if expr.is_ground() => match expr.as_lit() {
                Some(value) if value < 0 => Some(format!("dimension `{name}` is negative: {value}")),
                None => Some(format!("dimension `{name}` = `{}` overflows i64 or divides by zero", expr.normal_form())),
                _ => None,
            },
            _ => None,
        };
        let bound = self.substitutions.get(name)?.clone();
        let items = match &bound {
            Type::Pack(items) => items.as_slice(),
            other => std::slice::from_ref(other),
        };
        if let Some(message) = items.iter().find_map(invalid) {
            self.lower_panic(Operand::Constant(Constant::Str(message)));
            return Some(Operand::Constant(Constant::Int(0, IntWidth::I64)));
        }
        let is_value =
            |ty: &Type| matches!(ty, Type::Dim(_)) || matches!(ty, Type::Generic(name) if paco_types::is_atom(name));
        match &bound {
            Type::Pack(items) => {
                if !items.iter().all(is_value) {
                    return None;
                }
                let slice_ty = Type::Slice(Box::new(Type::Int(IntWidth::I64)));
                let slice = self.declare_local(None, slice_ty, false);
                let resume = self.reserve_block();
                self.finish_current(Terminator::Call {
                    target: CallTarget("slice_of_zeros".to_string()),
                    args: vec![Operand::Constant(Constant::Int(items.len() as i64, IntWidth::I64))],
                    destination: Some(Place::Local(slice)),
                    resume,
                });
                self.switch_to(resume);
                for (index, item) in items.iter().enumerate() {
                    let value = self.dim_value(item, name);
                    let element = Place::Index {
                        base: Box::new(Place::Local(slice)),
                        index: Box::new(Operand::Constant(Constant::Int(index as i64, IntWidth::I64))),
                    };
                    self.push(Statement::Assign(element, Rvalue::Use(value)));
                }
                Some(Operand::Move(Place::Local(slice)))
            }
            other if is_value(other) => Some(self.dim_value(other, name)),
            _ => None,
        }
    }

    fn own_generic_args(&self, call: &Expr) -> Vec<Type> {
        self.typed
            .call_generics(call)
            .map(|args| args.iter().map(|arg| self.symbolic(arg)).collect())
            .unwrap_or_default()
    }

    /// A constant of this module, by the name `module_constants` gives it.
    fn lower_const(&mut self, name: &str) -> Operand {
        let init = *self.registry.consts.get(name).unwrap_or_else(|| panic!("unresolved local `{name}`"));
        if let Some(constant) = fold_const(init, &self.registry.consts, self.typed, &|expr| self.layout_query(expr)) {
            return Operand::Constant(constant);
        }
        let ty = self.typed.type_of_const(init).cloned().unwrap_or(Type::Unknown);
        self.lower_evaluated_const(&const_symbol(&self.registry.own_qualifier, name), ty)
    }

    /// `expr` when it is a string literal or a constant that is one: static
    /// data, which a borrow of it may point to for as long as the program runs.
    fn lower_string_const(&mut self, expr: &Expr) -> Option<Operand> {
        let is_const = match expr {
            Expr::Literal(Literal::String(_), _) => true,
            Expr::Ident(name, _) => self.registry.consts.contains_key(name) && self.try_resolve(expr).is_none(),
            _ => self.typed.const_path(expr).is_some(),
        };
        (is_const && self.type_of(expr) == Type::String).then(|| self.lower_operand(expr))
    }

    /// A `&string` of `literal`, which `lower_string_const` gave.
    fn borrow_static(&mut self, literal: Operand) -> (Operand, Type) {
        let ty = Type::Borrow { mutable: false, ty: Box::new(Type::String) };
        let view = self.declare_local(None, ty.clone(), false);
        let place = Place::Deref { address: Box::new(literal), ty: Type::String };
        self.push(Statement::Assign(Place::Local(view), Rvalue::Ref { mutable: false, place }));
        (Operand::Copy(Place::Local(view)), ty)
    }

    fn lower_const_path(&mut self, path: &ConstPath, expr: &Expr) -> Operand {
        match path {
            ConstPath::Own(name) => self.lower_const(name),
            ConstPath::Imported(path) => self.lower_evaluated_const(&const_symbol("", path), self.type_of(expr)),
        }
    }

    /// The value compile-time evaluation gives the initializer whose body is
    /// `symbol`, lowered in the module that declares it (`lower_const_body`).
    fn lower_evaluated_const(&mut self, symbol: &str, ty: Type) -> Operand {
        let key: ComptimeKey = (None, symbol.to_string());
        if !self.in_comptime {
            if let Some(value) = self.instantiations.comptime_value(&key) {
                return self.materialize(&value);
            }
            self.instantiations.record_comptime_site(ComptimeSite {
                name: symbol.to_string(),
                key,
                span: self.span,
                ty: ty.clone(),
            });
        }
        self.emit_call(CallTarget(symbol.to_string()), Vec::new(), ty)
    }

    /// The value of a call of `size_of`, `align_of` or `offset_of`; `None` when
    /// `expr` is anything else.
    fn layout_query(&self, expr: &Expr) -> Option<Constant> {
        let Expr::Call { callee, args, .. } = expr else { return None };
        let Expr::Ident(name, _) = callee.as_ref() else { return None };
        if !paco_types::is_layout_query(name) || self.registry.function(name).is_some() {
            return None;
        }
        let ty = paco_types::erase_symbolic(self.own_generic_args(expr).first()?);
        let value = match (name.as_str(), &ty, args.as_slice()) {
            ("size_of", ..) => self.layouts.size_of(&ty),
            ("align_of", ..) => self.layouts.align_of(&ty),
            (_, Type::Struct(owner, owner_args), [Expr::Literal(Literal::String(field), _)]) => {
                self.layouts.struct_field(owner, owner_args, field).1
            }
            _ => return None,
        };
        Some(Constant::Int(i64::try_from(value).ok()?, IntWidth::I64))
    }

    /// The address of a bare `extern "C" fn` item's or foreign function's
    /// name used as a value (a C function pointer type coerces from
    /// either, per `ffi-unsafe`). `ty` is already known to be
    /// `Type::Fn(.., Some(_), _)` by the caller.
    fn lower_c_fn_pointer_address(&mut self, name: &str, ty: Type) -> Operand {
        let symbol = self.registry.symbol(name);
        let temp = self.declare_local(None, ty, false);
        self.push(Statement::Assign(Place::Local(temp), Rvalue::FuncAddr(symbol)));
        Operand::Copy(Place::Local(temp))
    }

    fn type_of(&self, expr: &Expr) -> Type {
        paco_types::erase_symbolic(&self.symbolic_type_of(expr))
    }

    fn push(&mut self, statement: Statement) {
        if self.dead == Some(self.current) {
            return;
        }
        self.statements.push(statement);
        self.statement_spans.push(self.span);
    }

    fn reserve_block(&mut self) -> BasicBlockId {
        let id = BasicBlockId(self.blocks.len() as u32);
        self.blocks.push(placeholder_block());
        self.spans.push(BlockSpans::default());
        id
    }

    fn finish_current(&mut self, terminator: Terminator) {
        let statements = std::mem::take(&mut self.statements);
        self.blocks[self.current.0 as usize] = BasicBlock { statements, terminator };
        self.spans[self.current.0 as usize] =
            BlockSpans { statements: std::mem::take(&mut self.statement_spans), terminator: Some(self.span) };
    }

    fn at<T>(&mut self, span: Span, lower: impl FnOnce(&mut Self) -> T) -> T {
        let outer = std::mem::replace(&mut self.span, span);
        let result = lower(self);
        self.span = outer;
        result
    }

    fn into_body(
        self,
        profile: Profile,
        param_count: usize,
        return_ty: Type,
        span: Span,
    ) -> (Body, Vec<(String, Body)>) {
        let mut body = Body {
            locals: self.locals,
            blocks: self.blocks,
            profile,
            param_count,
            return_ty,
            extern_c: false,
            generator_params: None,
            signature: None,
            span,
            spans: self.spans,
        };
        body.clear_unreached();
        (body, self.outlined)
    }

    fn switch_to(&mut self, id: BasicBlockId) {
        self.current = id;
    }

    fn terminate_and_abandon(&mut self, terminator: Terminator) {
        self.finish_current(terminator);
        let dead = self.reserve_block();
        self.switch_to(dead);
        self.dead = Some(dead);
    }

    fn lower_block(&mut self, block: &Block) -> Operand {
        self.push_scope();
        for statement in &block.stmts {
            self.lower_statement(statement);
            let temporaries = std::mem::take(self.temporaries.last_mut().expect("lower_block just pushed this scope"));
            if is_for_cursor(statement) {
                // `for x in e`: `x` may borrow what `e` made, which is dropped
                // after the cursor, when the loop ends.
                self.scope_locals.last_mut().expect("the loop's scope is open").splice(0..0, temporaries);
            } else {
                temporaries.into_iter().rev().for_each(|local| self.drop_local(local));
            }
        }
        let result = block
            .tail
            .as_deref()
            .map(|tail| {
                let operand = self.lower_operand(tail);
                let ty = self.type_of(tail);
                self.detach(operand, ty)
            })
            .unwrap_or(Operand::Constant(Constant::Unit));
        let depth = self.scopes.len() - 1;
        self.drop_scopes_from(depth, &result);
        self.pop_scope();
        // What uses the value drops it if it doesn't move it.
        self.temporaries.last_mut().expect("a block is in a scope").extend(owned_local(&result));
        result
    }

    fn lower_statement(&mut self, statement: &Stmt) {
        let span = match statement {
            Stmt::Let(let_stmt) => let_stmt.span,
            Stmt::Expr(expr) => expr_span(expr),
            Stmt::Item(_) => self.span,
        };
        self.at(span, |this| this.lower_statement_at(statement));
    }

    fn lower_statement_at(&mut self, statement: &Stmt) {
        {
            match statement {
                Stmt::Let(let_stmt) => {
                    let value = let_stmt.value.as_ref().expect("let without initializer");
                    let name = match &let_stmt.pattern {
                        Pat::Ident(name, _) => name.clone(),
                        Pat::Tuple(patterns, _) if self.makes_channel(value) => {
                            self.lower_channel_let(patterns, value);
                            return;
                        }
                        pattern => {
                            let ty = self.type_of(value);
                            let place = self.lower_place(value);
                            let unmatched = self.reserve_block();
                            self.lower_pattern_test(pattern, &place, &ty, None, unmatched);
                            let matched = self.reserve_block();
                            self.finish_current(Terminator::Goto(matched));
                            self.switch_to(unmatched);
                            self.finish_current(Terminator::Unreachable);
                            self.switch_to(matched);
                            self.bind_pattern_at(pattern, place, ty, let_stmt.mutable, None);
                            return;
                        }
                    };
                    let ty = self.type_of(value);
                    let rvalue = self.lower_rvalue(value);
                    let local = self.declare_local(Some(name), ty, let_stmt.mutable);
                    self.at(expr_span(value), |this| this.push(Statement::Assign(Place::Local(local), rvalue)));
                    self.bind(self.binding_id(&let_stmt.pattern), local);
                }
                Stmt::Expr(expr) => {
                    self.lower_operand(expr);
                }
                Stmt::Item(_) => {}
            }
        }
    }

    /// Builds `result_ty::Ok(ok_value)` / `::Err(err_value)` from `status`
    /// (every `paco-runtime-ffi` entry point's own `0 = success` convention).
    /// `result_ty` must be a `Result`-shaped enum with `Ok`/`Err` variants —
    /// the same one the calling program's own source declares (this
    /// compiler's `Result` has no source-independent prelude enum
    /// registration, only a prelude *type name* used for signatures; see
    /// `lower_try`, which resolves `?` against the identical convention).
    fn lower_ffi_result(&mut self, status: Operand, result_ty: Type, ok_value: Operand, err_value: Operand) -> Operand {
        assert!(matches!(result_ty, Type::Enum(..)), "expected an enum-typed FFI result, found {result_ty:?}");
        let result_local = self.declare_local(None, result_ty.clone(), false);

        let ok_block = self.reserve_block();
        let err_block = self.reserve_block();
        let join_block = self.reserve_block();
        self.finish_current(Terminator::SwitchInt {
            discriminant: status,
            targets: vec![(0, ok_block)],
            otherwise: err_block,
        });

        self.switch_to(ok_block);
        self.push(Statement::Assign(
            Place::Local(result_local),
            Rvalue::Aggregate { ty: result_ty.clone(), variant: Some("Ok".to_string()), fields: vec![ok_value] },
        ));
        self.finish_current(Terminator::Goto(join_block));

        self.switch_to(err_block);
        self.push(Statement::Assign(
            Place::Local(result_local),
            Rvalue::Aggregate { ty: result_ty.clone(), variant: Some("Err".to_string()), fields: vec![err_value] },
        ));
        self.finish_current(Terminator::Goto(join_block));

        self.switch_to(join_block);
        Operand::Move(Place::Local(result_local))
    }

    /// Materializes a field-less prelude error struct (`SendError`/
    /// `RecvError` — RFC 0013, the prelude, no source `Item::Struct` declaration, but
    /// `paco-mir::TypeLayouts` seeds a real zero-size layout for both; see
    /// its own doc comment) as an `Rvalue::Aggregate` value.
    fn lower_empty_error_struct(&mut self, name: &str) -> Operand {
        let ty = Type::Struct(name.to_string(), Vec::new());
        let local = self.declare_local(None, ty.clone(), false);
        self.push(Statement::Assign(Place::Local(local), Rvalue::Aggregate { ty, variant: None, fields: Vec::new() }));
        Operand::Move(Place::Local(local))
    }

    /// Lowers a method receiver for an intrinsic whose ABI takes the receiver's
    /// own pointer-sized handle, not a borrow of it. A `&Sender<T>` holds the
    /// address of the handle slot, while `paco_rt_send` expects the handle
    /// itself, so every borrow is stripped and its referent loaded. Ordinary
    /// methods still receive the borrow.
    fn lower_handle_receiver(&mut self, receiver: &Expr) -> Operand {
        let operand = self.lower_operand(receiver);
        Self::follow_handle(operand, self.type_of(receiver))
    }

    /// The handle behind the borrows `ty` starts with.
    fn follow_handle(mut operand: Operand, mut ty: Type) -> Operand {
        while let Type::Borrow { ty: referent, .. } = ty {
            operand = Operand::Copy(Place::Deref { address: Box::new(operand), ty: referent.as_ref().clone() });
            ty = *referent;
        }
        operand
    }

    /// Lowers `sender.send(value)` to a `paco_rt_send` call: marshals
    /// `value` through a freshly materialized local and its address (the
    /// FFI boundary takes raw bytes, not a typed value), then wraps the
    /// returned status in `Result<(), SendError>`.
    fn lower_channel_send(&mut self, receiver: &Expr, value: &Expr, call_expr: &Expr) -> Operand {
        let sender_operand = self.lower_handle_receiver(receiver);

        let value_ty = self.type_of(value);
        let value_rvalue = self.lower_rvalue(value);
        let value_local = self.declare_local(None, value_ty.clone(), false);
        self.push(Statement::Assign(Place::Local(value_local), value_rvalue));
        let value_ptr = self.declare_local(None, Type::Int(IntWidth::I64), false);
        self.push(Statement::Assign(
            Place::Local(value_ptr),
            Rvalue::Ref { mutable: false, place: Place::Local(value_local) },
        ));

        let status_local = self.declare_local(None, Type::Int(IntWidth::I32), false);
        let resume = self.reserve_block();
        self.finish_current(Terminator::Call {
            target: CallTarget("paco_rt_send".to_string()),
            args: vec![sender_operand, Operand::Copy(Place::Local(value_ptr))],
            destination: Some(Place::Local(status_local)),
            resume,
        });
        self.switch_to(resume);
        // The runtime owns the bytes now: on success they are queued, on
        // failure it drops them. The source has already been moved into
        // `value_local`, so clearing that local's ownership is what stops the
        // frame from dropping a value the channel still holds.
        self.push(Statement::Forget(Place::Local(value_local)));

        let send_error = self.lower_empty_error_struct("SendError");
        let result_ty = self.type_of(call_expr);
        self.lower_ffi_result(
            Operand::Copy(Place::Local(status_local)),
            result_ty,
            Operand::Constant(Constant::Unit),
            send_error,
        )
    }

    /// Lowers `sender.close()`/`receiver.close()` to a direct FFI call with
    /// no return value.
    fn lower_channel_close(&mut self, receiver: &Expr, target: &str) -> Operand {
        let receiver_operand = self.lower_handle_receiver(receiver);
        let resume = self.reserve_block();
        self.finish_current(Terminator::Call {
            target: CallTarget(target.to_string()),
            args: vec![receiver_operand],
            destination: None,
            resume,
        });
        self.switch_to(resume);
        Operand::Constant(Constant::Unit)
    }

    /// Lowers `receiver.recv()` to a `paco_rt_recv` call: allocates a local
    /// to receive the value's bytes (its address is the FFI's output
    /// pointer), then wraps the returned status in `Result<T, RecvError>`.
    fn lower_channel_recv(&mut self, receiver: &Expr, call_expr: &Expr) -> Operand {
        let receiver_operand = self.lower_handle_receiver(receiver);

        let result_ty = self.type_of(call_expr);
        let Type::Enum(_, type_args) = &result_ty else {
            panic!("Receiver::recv() should type-check to Result<T, RecvError>, found {result_ty:?}");
        };
        let value_ty = type_args[0].clone();

        let value_local = self.declare_local(None, value_ty, false);
        let value_ptr = self.declare_local(None, Type::Int(IntWidth::I64), false);
        self.push(Statement::Assign(
            Place::Local(value_ptr),
            Rvalue::Ref { mutable: true, place: Place::Local(value_local) },
        ));

        let status_local = self.declare_local(None, Type::Int(IntWidth::I32), false);
        let resume = self.reserve_block();
        self.finish_current(Terminator::Call {
            target: CallTarget("paco_rt_recv".to_string()),
            args: vec![receiver_operand, Operand::Copy(Place::Local(value_ptr))],
            destination: Some(Place::Local(status_local)),
            resume,
        });
        self.switch_to(resume);

        let recv_error = self.lower_empty_error_struct("RecvError");
        self.lower_ffi_result(
            Operand::Copy(Place::Local(status_local)),
            result_ty,
            Operand::Move(Place::Local(value_local)),
            recv_error,
        )
    }

    /// Lowers `receiver.next()` to the same `paco_rt_recv` call as `recv`,
    /// wrapping the status into `Option<T>`: `Some(value)` on success and
    /// `None` once the channel is closed and empty.
    fn lower_channel_next(&mut self, receiver: &Expr, call_expr: &Expr) -> Operand {
        let receiver_operand = self.lower_handle_receiver(receiver);

        let option_ty = self.type_of(call_expr);
        let Type::Enum(_, type_args) = &option_ty else {
            panic!("Receiver::next() should type-check to Option<T>, found {option_ty:?}");
        };
        let value_ty = type_args[0].clone();

        let value_local = self.declare_local(None, value_ty, false);
        let value_ptr = self.declare_local(None, Type::Int(IntWidth::I64), false);
        self.push(Statement::Assign(
            Place::Local(value_ptr),
            Rvalue::Ref { mutable: true, place: Place::Local(value_local) },
        ));

        let status_local = self.declare_local(None, Type::Int(IntWidth::I32), false);
        let resume = self.reserve_block();
        self.finish_current(Terminator::Call {
            target: CallTarget("paco_rt_recv".to_string()),
            args: vec![receiver_operand, Operand::Copy(Place::Local(value_ptr))],
            destination: Some(Place::Local(status_local)),
            resume,
        });
        self.switch_to(resume);

        let result_local = self.declare_local(None, option_ty.clone(), false);
        let some_id = self.reserve_block();
        let none_id = self.reserve_block();
        let join_id = self.reserve_block();
        self.finish_current(Terminator::SwitchInt {
            discriminant: Operand::Copy(Place::Local(status_local)),
            targets: vec![(0, some_id)],
            otherwise: none_id,
        });

        self.switch_to(some_id);
        self.push(Statement::Assign(
            Place::Local(result_local),
            Rvalue::Aggregate {
                ty: option_ty.clone(),
                variant: Some("Some".to_string()),
                fields: vec![Operand::Move(Place::Local(value_local))],
            },
        ));
        self.finish_current(Terminator::Goto(join_id));

        self.switch_to(none_id);
        self.push(Statement::Assign(
            Place::Local(result_local),
            Rvalue::Aggregate { ty: option_ty, variant: Some("None".to_string()), fields: Vec::new() },
        ));
        self.finish_current(Terminator::Goto(join_id));

        self.switch_to(join_id);
        Operand::Move(Place::Local(result_local))
    }

    fn lower_task_panic_is_cancelled(&mut self, receiver: &Expr) -> Operand {
        let base = Box::new(self.lower_place_through_borrows(receiver));
        Operand::Copy(Place::Field { base, field: "cancelled".to_string() })
    }

    /// Lowers `panic.message()`: the panic's own string, copied because a
    /// `&self` method cannot move it to the caller. `string_concat` with an
    /// empty string is the copy `string::clone` builds.
    fn lower_task_panic_message(&mut self, receiver: &Expr) -> Operand {
        let message_place =
            Place::Field { base: Box::new(self.lower_place_through_borrows(receiver)), field: "message".to_string() };
        let string_ref = Type::Borrow { mutable: false, ty: Box::new(Type::String) };

        let message_ref = self.declare_local(None, string_ref.clone(), false);
        self.push(Statement::Assign(Place::Local(message_ref), Rvalue::Ref { mutable: false, place: message_place }));
        let empty = self.declare_local(None, Type::String, false);
        self.push(Statement::Assign(Place::Local(empty), Rvalue::Use(Operand::Constant(Constant::Str(String::new())))));
        let empty_ref = self.declare_local(None, string_ref, false);
        self.push(Statement::Assign(
            Place::Local(empty_ref),
            Rvalue::Ref { mutable: false, place: Place::Local(empty) },
        ));

        self.emit_call(
            CallTarget("string_concat".to_string()),
            vec![Operand::Copy(Place::Local(message_ref)), Operand::Copy(Place::Local(empty_ref))],
            Type::String,
        )
    }

    /// The place a method receiver names once its borrows are removed: a
    /// `&TaskPanic` receiver means the `TaskPanic` that borrow points at.
    fn lower_place_through_borrows(&mut self, expr: &Expr) -> Place {
        let mut place = self.lower_place(expr);
        let mut ty = self.type_of(expr);
        while let Type::Borrow { ty: referent, .. } = ty {
            let referent = (*referent).clone();
            place = Place::Deref { address: Box::new(Operand::Copy(place)), ty: referent.clone() };
            ty = referent;
        }
        place
    }

    /// The place a field or an index projects from. A borrow in a local is seen
    /// through by the projection itself; one stored anywhere else (`it.data`
    /// with `data: &[]T`) is followed first.
    fn lower_projection_base(&mut self, base: &Expr) -> Place {
        self.through_shared(base, |this| this.lower_projection_base_at(base))
    }

    fn lower_projection_base_at(&mut self, base: &Expr) -> Place {
        let ty = self.type_of(base);
        let Type::Borrow { ty: referent, .. } = &ty else {
            return match self.borrowed_self(base) {
                // A closure's environment holds the borrow, so it is followed here too.
                Some(Captured { place: place @ Place::Deref { .. }, .. }) => {
                    Place::Deref { address: Box::new(Operand::Copy(place)), ty }
                }
                _ => self.lower_place(base),
            };
        };
        if matches!(referent.as_ref(), Type::Borrow { .. }) {
            return self.lower_place_through_borrows(base);
        }
        match self.lower_place(base) {
            place @ Place::Local(_) => place,
            place => Place::Deref { address: Box::new(Operand::Copy(place)), ty: referent.as_ref().clone() },
        }
    }

    /// Lowers `generator.next()` to a call of the generator's resume function
    /// (`crate::generator`), whose result says whether it wrote an item. A
    /// panic in the body goes on unwinding here, as from any call.
    fn lower_generator_next(&mut self, receiver: &Expr, call_expr: &Expr) -> Operand {
        let generator = match self.lower_handle_receiver(receiver) {
            Operand::Move(place) => Operand::Copy(place),
            operand => operand,
        };

        let option_ty = self.type_of(call_expr);
        let Type::Enum(_, type_args) = &option_ty else {
            panic!("Generator::next() should type-check to Option<T>, found {option_ty:?}");
        };
        let elem_ty = type_args[0].clone();

        let value_local = self.declare_local(None, elem_ty, false);
        let value_ptr = self.declare_local(None, address_ty(), false);
        self.push(Statement::Assign(
            Place::Local(value_ptr),
            Rvalue::Ref { mutable: true, place: Place::Local(value_local) },
        ));
        let resume_fn = self.declare_local(None, address_ty(), false);
        self.push(Statement::Assign(
            Place::Local(resume_fn),
            Rvalue::Load { address: generator.clone(), ty: address_ty() },
        ));

        let yielded = self.declare_local(None, Type::Bool, false);
        let resume = self.reserve_block();
        self.finish_current(Terminator::CallIndirect {
            callee: Operand::Copy(Place::Local(resume_fn)),
            args: vec![generator, Operand::Copy(Place::Local(value_ptr))],
            destination: Some(Place::Local(yielded)),
            resume,
            c_signature: None,
        });
        self.switch_to(resume);

        let result_local = self.declare_local(None, option_ty.clone(), false);
        let some_id = self.reserve_block();
        let none_id = self.reserve_block();
        let join_id = self.reserve_block();
        self.finish_current(Terminator::SwitchInt {
            discriminant: Operand::Copy(Place::Local(yielded)),
            targets: vec![(1, some_id)],
            otherwise: none_id,
        });

        self.switch_to(some_id);
        self.push(Statement::Assign(
            Place::Local(result_local),
            Rvalue::Aggregate {
                ty: option_ty.clone(),
                variant: Some("Some".to_string()),
                fields: vec![Operand::Move(Place::Local(value_local))],
            },
        ));
        self.finish_current(Terminator::Goto(join_id));

        self.switch_to(none_id);
        self.push(Statement::Assign(
            Place::Local(result_local),
            Rvalue::Aggregate { ty: option_ty, variant: Some("None".to_string()), fields: Vec::new() },
        ));
        self.finish_current(Terminator::Goto(join_id));

        self.switch_to(join_id);
        Operand::Move(Place::Local(result_local))
    }

    fn lower_join_handle_join(&mut self, receiver: &Expr, call_expr: &Expr) -> Operand {
        // The runtime only reads the handle, which is dropped with its owner.
        let handle_operand = self.lower_handle_receiver(receiver);

        let result_ty = self.type_of(call_expr);
        let Type::Enum(_, type_args) = &result_ty else {
            panic!("JoinHandle::join() should type-check to Result<T, TaskPanic>, found {result_ty:?}");
        };
        let value_ty = type_args[0].clone();
        let unit = matches!(value_ty, Type::Unit | Type::Never);
        let value_len = if unit { 0 } else { RESULT_SLOT_LEN };

        // The thunk `Store`d its result in one slot, an aggregate as a heap box.
        let slot = self.declare_local(None, Type::Int(IntWidth::I64), false);
        let value_ptr = self.declare_local(None, Type::Int(IntWidth::I64), false);
        let pointer = if unit {
            Rvalue::Use(Operand::Constant(Constant::Int(0, IntWidth::I64)))
        } else {
            Rvalue::Ref { mutable: true, place: Place::Local(slot) }
        };
        self.push(Statement::Assign(Place::Local(value_ptr), pointer));
        let message = self.declare_local(None, Type::String, false);
        let message_ptr = self.declare_local(None, Type::Int(IntWidth::I64), false);
        self.push(Statement::Assign(
            Place::Local(message_ptr),
            Rvalue::Ref { mutable: true, place: Place::Local(message) },
        ));

        let status_local = self.declare_local(None, Type::Int(IntWidth::I32), false);
        let resume = self.reserve_block();
        self.finish_current(Terminator::Call {
            target: CallTarget("paco_rt_join".to_string()),
            args: vec![
                handle_operand,
                Operand::Copy(Place::Local(value_ptr)),
                Operand::Constant(Constant::Int(value_len, IntWidth::I64)),
                Operand::Copy(Place::Local(message_ptr)),
            ],
            destination: Some(Place::Local(status_local)),
            resume,
        });
        self.switch_to(resume);

        let result_local = self.declare_local(None, result_ty.clone(), false);
        let result_ty_err = result_ty.clone();
        let ok_block = self.reserve_block();
        let panic_block = self.reserve_block();
        let join_block = self.reserve_block();
        self.finish_current(Terminator::SwitchInt {
            discriminant: Operand::Copy(Place::Local(status_local)),
            targets: vec![(0, ok_block)],
            otherwise: panic_block,
        });

        self.switch_to(ok_block);
        let value = if unit {
            Operand::Constant(Constant::Unit)
        } else {
            Operand::Move(Place::Local(self.load_owned(None, value_ptr, value_ty)))
        };
        self.push(Statement::Assign(
            Place::Local(result_local),
            Rvalue::Aggregate { ty: result_ty, variant: Some("Ok".to_string()), fields: vec![value] },
        ));
        self.finish_current(Terminator::Goto(join_block));

        self.switch_to(panic_block);
        let task_panic_ty = Type::Struct("TaskPanic".to_string(), Vec::new());
        let cancelled = self.declare_local(None, Type::Bool, false);
        let is_cancelled = Operand::Constant(Constant::Int(2, IntWidth::I32));
        self.push(Statement::Assign(
            Place::Local(cancelled),
            Rvalue::BinaryOp(BinOp::Eq, Operand::Copy(Place::Local(status_local)), is_cancelled),
        ));
        let task_panic = self.declare_local(None, task_panic_ty.clone(), false);
        let fields = vec![Operand::Move(Place::Local(message)), Operand::Copy(Place::Local(cancelled))];
        self.push(Statement::Assign(
            Place::Local(task_panic),
            Rvalue::Aggregate { ty: task_panic_ty, variant: None, fields },
        ));
        self.push(Statement::Assign(
            Place::Local(result_local),
            Rvalue::Aggregate {
                ty: result_ty_err,
                variant: Some("Err".to_string()),
                fields: vec![Operand::Move(Place::Local(task_panic))],
            },
        ));
        self.finish_current(Terminator::Goto(join_block));

        self.switch_to(join_block);
        Operand::Move(Place::Local(result_local))
    }

    /// Lowers `let (tx, rx) = channel<T>(capacity: N)` — the only shape
    /// `Pat::Tuple` is ever used for in this language today (confirmed:
    /// there is no tuple-literal expression syntax at all, and `channel`'s
    /// prelude-registered 2-tuple return is the only producer of
    /// `Type::Tuple`), so this is deliberately a special case for exactly
    /// this call, not general tuple-pattern lowering.
    ///
    /// `paco_rt_channel` writes its two opaque handles through output
    /// pointers rather than returning a 2-pointer struct by value (see
    /// `paco-runtime-ffi`'s own doc comment on it), so this takes the
    /// address of `tx`/`rx`'s own locals (`Rvalue::Ref`) and passes them as
    /// ordinary call arguments — no multi-destination `Terminator::Call`
    /// needed.
    fn lower_channel_let(&mut self, patterns: &[Pat], value: &Expr) {
        let Expr::Call { callee, args, .. } = value else {
            panic!("a tuple let-pattern's initializer must be a `channel<T>(...)` call")
        };
        let Expr::Ident(callee_name, _) = callee.as_ref() else {
            unreachable!("the caller matched a `channel` identifier callee")
        };
        assert_eq!(callee_name, "channel", "a tuple let-pattern's initializer must be `channel<T>(...)`");
        let [tx @ Pat::Ident(tx_name, _), rx @ Pat::Ident(rx_name, _)] = patterns else {
            panic!("channel<T>(...) must be destructured into exactly two identifier bindings")
        };

        let (sender_ty, receiver_ty) = match self.type_of(value) {
            Type::Tuple(elements) if elements.len() == 2 => (elements[0].clone(), elements[1].clone()),
            other => panic!("channel<T>(...) should type-check to a 2-tuple, found {other:?}"),
        };

        let capacity = self.lower_operand(&args[0]);
        let capacity = self.checked_capacity(capacity);
        let Type::Struct(_, sender_args) = &sender_ty else {
            panic!("`channel<T>` should type-check to a tuple of `Sender<T>` and `Receiver<T>`, found {sender_ty:?}")
        };
        let element_ty = sender_args
            .first()
            .unwrap_or_else(|| panic!("`Sender` should carry its element type, found {sender_ty:?}"))
            .clone();
        let element_size = self.layouts.size_of(&element_ty);
        let element_align = self.layouts.align_of(&element_ty);
        let drop_glue = self.declare_local(None, Type::Int(IntWidth::I64), false);
        self.push(Statement::Assign(Place::Local(drop_glue), Rvalue::DropGlue(element_ty)));

        let raw_sender = self.declare_local(None, Type::Int(IntWidth::I64), false);
        let raw_receiver = self.declare_local(None, Type::Int(IntWidth::I64), false);
        let sender_ptr = self.declare_local(None, Type::Int(IntWidth::I64), false);
        self.push(Statement::Assign(
            Place::Local(sender_ptr),
            Rvalue::Ref { mutable: true, place: Place::Local(raw_sender) },
        ));
        let receiver_ptr = self.declare_local(None, Type::Int(IntWidth::I64), false);
        self.push(Statement::Assign(
            Place::Local(receiver_ptr),
            Rvalue::Ref { mutable: true, place: Place::Local(raw_receiver) },
        ));

        let resume = self.reserve_block();
        self.finish_current(Terminator::Call {
            target: CallTarget("paco_rt_channel".to_string()),
            args: vec![
                capacity,
                Operand::Constant(Constant::Int(element_size as i64, IntWidth::I64)),
                Operand::Constant(Constant::Int(element_align as i64, IntWidth::I64)),
                Operand::Copy(Place::Local(drop_glue)),
                Operand::Copy(Place::Local(sender_ptr)),
                Operand::Copy(Place::Local(receiver_ptr)),
            ],
            destination: None,
            resume,
        });
        self.switch_to(resume);

        let sender_local = self.declare_local(Some(tx_name.clone()), sender_ty, false);
        let receiver_local = self.declare_local(Some(rx_name.clone()), receiver_ty, false);
        self.push(Statement::Assign(Place::Local(sender_local), Rvalue::Use(Operand::Copy(Place::Local(raw_sender)))));
        self.push(Statement::Assign(
            Place::Local(receiver_local),
            Rvalue::Use(Operand::Copy(Place::Local(raw_receiver))),
        ));

        self.bind(self.binding_id(tx), sender_local);
        self.bind(self.binding_id(rx), receiver_local);
    }

    /// Panics unless a channel of this `capacity` can hold a value.
    fn checked_capacity(&mut self, capacity: Operand) -> Operand {
        if matches!(capacity, Operand::Constant(Constant::Int(1.., _))) {
            return capacity;
        }
        let value = self.declare_local(None, Type::Int(IntWidth::I64), false);
        self.push(Statement::Assign(Place::Local(value), Rvalue::Use(capacity)));
        let empty = self.declare_local(None, Type::Bool, false);
        let one = Operand::Constant(Constant::Int(1, IntWidth::I64));
        let compare = Rvalue::BinaryOp(BinOp::Lt, Operand::Copy(Place::Local(value)), one);
        self.push(Statement::Assign(Place::Local(empty), compare));
        let (valid, invalid) = (self.reserve_block(), self.reserve_block());
        self.finish_current(Terminator::SwitchInt {
            discriminant: Operand::Copy(Place::Local(empty)),
            targets: vec![(0, valid)],
            otherwise: invalid,
        });
        self.switch_to(invalid);
        self.lower_panic(Operand::Constant(Constant::Str("channel capacity must be at least 1".to_string())));
        self.switch_to(valid);
        Operand::Copy(Place::Local(value))
    }

    /// The free variables of `expr` — every identifier it references that
    /// is already bound in an enclosing scope at the point `expr` appears
    /// (a `spawn` operand or an `iter fn` body) — exactly the set that
    /// must become a thunk's captured parameters, since the outlined
    /// function has no access to the caller's own locals. Reimplements the
    /// walk `paco-borrow`'s existing spawn-capture move-checking already
    /// performs (design.md accepts duplicating it rather than adding a
    /// `paco-mir` → `paco-borrow` dependency), deduplicated, in
    /// first-reference order for deterministic thunk parameter ordering.
    /// A referenced name that does *not* resolve in the current scope
    /// (a function name, an enum/struct constructor path segment) is
    /// simply not a local and is silently excluded — not every identifier
    /// `Expr::Ident` ever appears as names a captured variable.
    fn free_variables(&self, expr: &Expr) -> Vec<(LocalId, Captured)> {
        let mut seen = std::collections::HashSet::new();
        let mut captures = Vec::new();
        for (name, span) in collect_referenced_idents(expr) {
            let Some(id) = self.typed.locals().get(&name, span) else {
                continue;
            };
            if seen.insert(id)
                && let Some(local) = self.resolve(id)
            {
                captures.push((id, local));
            }
        }
        captures
    }

    /// Trusted to only appear inside an `iter fn` body: the type checker
    /// rejects `yield` anywhere else (`PACO-E0326`).
    fn lower_yield(&mut self, value: &Expr) -> Operand {
        let value_ty = self.type_of(value);
        let value_rvalue = self.lower_rvalue(value);
        let value_local = self.declare_local(None, value_ty, false);
        self.push(Statement::Assign(Place::Local(value_local), value_rvalue));
        let resume = self.reserve_block();
        self.finish_current(Terminator::Yield { value: Operand::Move(Place::Local(value_local)), resume });
        self.switch_to(resume);
        Operand::Constant(Constant::Unit)
    }

    /// `spawn f(args)` evaluates `args` here, in the spawner, like an
    /// ordinary call (paco-borrow's `check_spawn`): an argument that only
    /// reads a local (`a.clone()`) leaves it owned by the spawner, and the
    /// task receives the argument's value, not the locals it was computed
    /// from. Only the callee's own free variables are captured.
    /// `spawn recv.m(args)` evaluates `recv` here too, and its value moves
    /// into the task, which owns what `m` borrows.
    fn lower_spawn(&mut self, operand: &Expr) -> Operand {
        match operand {
            Expr::Call { callee, args, .. } if self.calls_value(operand) => {
                let evaluated: Vec<&Expr> = std::iter::once(callee.as_ref()).chain(args).collect();
                self.lower_spawn_via(operand, None, &evaluated, "paco_rt_spawn")
            }
            Expr::Call { callee, args, .. } if self.lowers_arguments_as_operands(callee) => {
                let args: Vec<&Expr> = args.iter().collect();
                self.lower_spawn_via(operand, Some(callee), &args, "paco_rt_spawn")
            }
            Expr::MethodCall { receiver, args, .. } => {
                let evaluated: Vec<&Expr> = std::iter::once(receiver.as_ref()).chain(args).collect();
                self.lower_spawn_via(operand, None, &evaluated, "paco_rt_spawn")
            }
            _ => self.lower_spawn_via(operand, Some(operand), &[], "paco_rt_spawn"),
        }
    }

    /// Whether `lower_call` lowers every argument of a call to `callee`
    /// through `lower_operand`, where `evaluated` can stand in for it.
    fn lowers_arguments_as_operands(&self, callee: &Expr) -> bool {
        let Expr::Ident(name, _) = callee else { return true };
        if self.try_resolve(callee).is_some() {
            return true;
        }
        match self.registry.function(name) {
            Some(function) => {
                !is_comptime_only(function) && !is_builtin_grad(function) && !is_builtin_test_assert(function)
            }
            None => name != "slice_sort_native" && !paco_types::is_layout_query(name),
        }
    }

    /// Outlines `operand` into a task. `captured` is the part of it whose
    /// free variables move into the task; `args` are evaluated here and
    /// handed to the task by value.
    fn lower_spawn_via(&mut self, operand: &Expr, captured: Option<&Expr>, args: &[&Expr], entry: &str) -> Operand {
        let arg_values = self.lower_operands(args.iter().copied());
        let captures = captured.map(|captured| self.free_variables(captured)).unwrap_or_default();
        let dims = self.dimension_captures();
        let result_ty = match self.type_of(operand) {
            // `spawn_blocking(f)`: the task calls the function value it is given.
            Type::Fn(_, ret, None, ..) if entry == "paco_rt_spawn_blocking" && !args.is_empty() => *ret,
            ty => ty,
        };

        let thunk_name = fresh_thunk_name("spawn");
        let thunk_body = self.outline_thunk(operand, &captures, args, &dims, &result_ty);
        self.outlined.push((thunk_name.clone(), thunk_body));

        let slots = captures.len() + args.len();
        let captures_size = ((slots + dims.len()) as i64) * 8;
        let buffer = self.declare_local(None, Type::Int(IntWidth::I64), false);
        self.push(Statement::Assign(
            Place::Local(buffer),
            Rvalue::RawAlloc { size: captures_size as u64, align: 8, offset: 0 },
        ));
        for (index, (value, ty)) in arg_values.into_iter().enumerate() {
            let slot_addr = self.offset_address(buffer, ((captures.len() + index) as i64) * 8);
            self.push(Statement::Store { address: Operand::Copy(Place::Local(slot_addr)), value, ty });
        }
        for (index, (_, captured)) in captures.iter().enumerate() {
            let capture_ty = captured.ty.clone();
            let slot_addr = self.offset_address(buffer, (index as i64) * 8);
            let place = captured.place.clone();
            let value = if self.is_copy(&capture_ty) { Operand::Copy(place) } else { Operand::Move(place) };
            self.push(Statement::Store { address: Operand::Copy(Place::Local(slot_addr)), value, ty: capture_ty });
        }
        self.store_dimension_captures(buffer, (slots as i64) * 8, &dims);

        let thunk_addr = self.declare_local(None, Type::Int(IntWidth::I64), false);
        self.push(Statement::Assign(Place::Local(thunk_addr), Rvalue::FuncAddr(thunk_name)));

        let result_len = if matches!(result_ty, Type::Unit | Type::Never) { 0 } else { RESULT_SLOT_LEN };

        let handle_ty = Type::Struct("JoinHandle".to_string(), vec![result_ty]);
        let handle_local = self.declare_local(None, handle_ty, false);
        let resume = self.reserve_block();
        self.finish_current(Terminator::Call {
            target: CallTarget(entry.to_string()),
            args: vec![
                Operand::Copy(Place::Local(thunk_addr)),
                Operand::Copy(Place::Local(buffer)),
                Operand::Constant(Constant::Int(captures_size, IntWidth::I64)),
                Operand::Constant(Constant::Int(result_len, IntWidth::I64)),
            ],
            destination: Some(Place::Local(handle_local)),
            resume,
        });
        self.switch_to(resume);
        Operand::Move(Place::Local(handle_local))
    }

    /// Reads a value moved into memory at `address` into a fresh local that
    /// owns it.
    fn load_owned(&mut self, name: Option<String>, address: Local, ty: Type) -> Local {
        let loaded = self.declare_local(None, ty.clone(), false);
        self.push(Statement::Assign(
            Place::Local(loaded),
            Rvalue::Load { address: Operand::Copy(Place::Local(address)), ty: ty.clone() },
        ));
        let owner = self.declare_local(name, ty.clone(), false);
        if self.is_copy(&ty) {
            self.push(Statement::Assign(Place::Local(owner), Rvalue::Use(Operand::Copy(Place::Local(loaded)))));
        } else {
            self.push(Statement::Assign(Place::Local(owner), Rvalue::Use(Operand::Move(Place::Local(loaded)))));
            self.push(Statement::FreeBox { address: Operand::Copy(Place::Local(address)), ty });
        }
        owner
    }

    /// `self.declare_local` + `Statement::Assign` computing `base + offset`
    /// as a fresh `i64`-typed local — used to index into a raw captures
    /// buffer a fixed number of 8-byte slots from its start.
    fn offset_address(&mut self, base: Local, offset: i64) -> Local {
        let addr = self.declare_local(None, Type::Int(IntWidth::I64), false);
        self.push(Statement::Assign(
            Place::Local(addr),
            Rvalue::BinaryOp(
                BinOp::Add,
                Operand::Copy(Place::Local(base)),
                Operand::Constant(Constant::Int(offset, IntWidth::I64)),
            ),
        ));
        addr
    }

    /// Builds `operand`'s outlined thunk body: a fresh top-level function
    /// taking exactly `(captures: i64, result_out: i64)` — matching
    /// `paco_rt_spawn`'s fixed C ABI, which calls every thunk with exactly
    /// these two pointers and expects no return value — that unpacks each
    /// captured variable from its 8-byte slot, lowers `operand` itself in
    /// that freshly bound scope, and writes the result through
    /// `result_out` (`Statement::Store`) instead of `Terminator::Return`.
    fn outline_thunk(
        &mut self,
        operand: &Expr,
        captures: &[(LocalId, Captured)],
        args: &[&Expr],
        dims: &[(String, Operand)],
        result_ty: &Type,
    ) -> Body {
        let mut thunk = self.outlined_lowerer(result_ty.clone());

        thunk.span = expr_span(operand);
        let captures_param = thunk.declare_local(Some("__captures".to_string()), Type::Int(IntWidth::I64), false);
        let result_param = thunk.declare_local(Some("__result_out".to_string()), Type::Int(IntWidth::I64), false);
        thunk.load_dimension_captures(captures_param, ((captures.len() + args.len()) as i64) * 8, dims);

        for (index, (id, outer)) in captures.iter().enumerate() {
            let slot_addr = thunk.offset_address(captures_param, (index as i64) * 8);
            let value_local = thunk.load_owned(outer.name.clone(), slot_addr, outer.ty.clone());
            thunk.bind(*id, value_local);
        }
        for (index, arg) in args.iter().enumerate() {
            let slot_addr = thunk.offset_address(captures_param, ((captures.len() + index) as i64) * 8);
            let value_local = thunk.load_owned(None, slot_addr, self.type_of(arg));
            thunk.evaluated.insert(*arg, value_local);
            // A slice receiver's `len` and the dimension intrinsics read their receiver as a place.
            thunk.evaluated_places.insert(*arg, Place::Local(value_local));
        }

        // A task that is cancelled already ends here, dropping what it was given.
        thunk.emit_call(CallTarget("paco_rt_start_task".to_string()), Vec::new(), Type::Unit);
        let result_operand = match args {
            [work] if std::ptr::eq(*work, operand) => {
                let (Operand::Copy(work) | Operand::Move(work)) = thunk.lower_operand(operand) else {
                    unreachable!("a function value is never a constant")
                };
                thunk.call_closure(work, Vec::new(), result_ty.clone())
            }
            _ => thunk.lower_operand(operand),
        };
        if !matches!(result_ty, Type::Unit | Type::Never) {
            thunk.push(Statement::Store {
                address: Operand::Copy(Place::Local(result_param)),
                value: result_operand,
                ty: result_ty.clone(),
            });
        }
        thunk.finish_current(Terminator::Return(Operand::Constant(Constant::Unit)));

        self.outlined.append(&mut thunk.outlined);
        thunk.into_body(self.profile, 2, Type::Unit, expr_span(operand)).0
    }

    /// The integer an enum with a `#[repr]` is stored as; any other operand
    /// unchanged.
    fn enum_as_int(&mut self, operand: Operand, ty: &Type) -> Operand {
        let (Some(width), Operand::Copy(place) | Operand::Move(place)) =
            (self.layouts.enum_repr_width(strip_borrow(ty)), &operand)
        else {
            return operand;
        };
        let mut statements = Vec::new();
        let int = crate::c_abi::enum_to_int(&mut self.locals, &mut statements, place.clone(), width);
        statements.into_iter().for_each(|statement| self.push(statement));
        int
    }

    /// Calls a C function pointer value directly with the C calling
    /// convention: unlike a closure, `pointer` is the callee's address
    /// itself (no environment to load or thread through as a hidden first
    /// argument) — matching how the value crossed in from or will cross
    /// out to C in the first place.
    fn lower_c_fn_pointer_call(&mut self, pointer: Place, args: &[Expr], expr: &Expr) -> Operand {
        let mut callee = Operand::Copy(pointer);
        if args.iter().any(has_effects) {
            callee = self.freeze(callee, &Type::Int(IntWidth::I64));
        }
        let operands = self.lower_operand_values(args);
        let lowered = operands
            .into_iter()
            .zip(args)
            .map(|(operand, arg)| self.enum_as_int(operand, &self.type_of(arg)))
            .collect();
        let ty = self.type_of(expr);
        let in_c = |ty: Type| self.layouts.enum_repr_width(strip_borrow(&ty)).map_or(ty, Type::Int);
        let returned = in_c(ty.clone());
        let params = args.iter().map(|arg| in_c(self.type_of(arg))).collect();
        let destination = if matches!(ty, Type::Unit) {
            None
        } else {
            Some(Place::Local(self.declare_local(None, returned.clone(), false)))
        };
        let resume = self.reserve_block();
        self.finish_current(Terminator::CallIndirect {
            callee,
            args: lowered,
            destination: destination.clone(),
            resume,
            c_signature: Some(Box::new((params, returned.clone()))),
        });
        self.switch_to(resume);
        if let (true, Some(Place::Local(int))) = (returned != ty, &destination) {
            let value = self.declare_local(None, ty.clone(), false);
            let mut statements = Vec::new();
            crate::c_abi::int_to_enum(&mut self.locals, &mut statements, *int, &ty, Place::Local(value));
            statements.into_iter().for_each(|statement| self.push(statement));
            return if self.is_copy(&ty) {
                Operand::Copy(Place::Local(value))
            } else {
                Operand::Move(Place::Local(value))
            };
        }
        match destination {
            Some(place) if self.is_copy(&ty) => Operand::Copy(place),
            Some(place) => Operand::Move(place),
            None => Operand::Constant(Constant::Unit),
        }
    }

    /// A call of a prelude function that lowering expands in place; `None` when
    /// `name` is no such function.
    fn lower_builtin(&mut self, name: &str, args: &[Expr], call: &Expr) -> Option<Operand> {
        match (name, args) {
            ("ptr_null" | "ptr_null_mut", []) => Some(Operand::Constant(Constant::Int(0, IntWidth::I64))),
            ("array_of_zeros", []) => {
                let ty = self.type_of(call);
                let array = self.declare_local(None, ty.clone(), false);
                let zeros = Rvalue::Aggregate { ty, variant: None, fields: Vec::new() };
                self.push(Statement::Assign(Place::Local(array), zeros));
                Some(Operand::Move(Place::Local(array)))
            }
            ("slice_sort_native", [xs, len]) => Some(self.lower_slice_sort_native(xs, len)),
            _ => self.layout_query(call).map(Operand::Constant),
        }
    }

    /// Whether `call` is a `value(..)` that calls the value's `call` method.
    fn calls_value(&self, call: &Expr) -> bool {
        self.typed.value_calls().contains(call)
    }

    /// Whether `value` is a call of the prelude's `channel`, and not of a
    /// function or a variable of the program with that name.
    fn makes_channel(&mut self, value: &Expr) -> bool {
        let Expr::Call { callee, .. } = value else { return false };
        matches!(callee.as_ref(), Expr::Ident(name, _) if name == "channel")
            && self.registry.function("channel").is_none()
            && self.try_resolve(callee).is_none()
    }

    fn lower_call(&mut self, expr: &Expr) -> Operand {
        let Expr::Call { callee, args, .. } = expr else { unreachable!() };
        if self.calls_value(expr) {
            return self.lower_method_call(callee, CALL_METHOD, args, expr);
        }
        let Expr::Ident(name, _) = callee.as_ref() else {
            let place = self.lower_place(callee);
            let (place, ty) = self.function_place(place, self.type_of(callee));
            return match ty {
                Type::Fn(_, _, Some(_), ..) => self.lower_c_fn_pointer_call(place, args, expr),
                _ => self.lower_closure_call(place, args, expr),
            };
        };
        if let Some(Captured { place, ty, .. }) = self.try_resolve(callee) {
            let (place, ty) = self.function_place(place, ty);
            match ty {
                Type::Fn(_, _, Some(_), ..) => return self.lower_c_fn_pointer_call(place, args, expr),
                Type::Fn(..) => return self.lower_closure_call(place, args, expr),
                _ => {}
            }
        }
        if !self.in_comptime && self.registry.function(name).is_some_and(is_comptime_only) {
            return self.lower_comptime(expr, expr);
        }
        if self.registry.function(name).is_none()
            && let Some(value) = self.lower_builtin(name, args, expr)
        {
            return value;
        }
        if name == "panic" && self.registry.function(name).is_none() {
            return self.lower_explicit_panic(args.first(), expr);
        }
        if name == "todo" && self.registry.function(name).is_none() {
            return self.lower_todo(args.first(), expr);
        }
        if name == "print"
            && self.registry.function(name).is_none()
            && let [arg] = args.as_slice()
            && let Some(text) = self.lower_displayed(arg, expr)
        {
            return self.emit_call(CallTarget("print".to_string()), vec![text], Type::Unit);
        }
        if name == "spawn_blocking"
            && self.registry.function(name).is_none()
            && let [work] = args.as_slice()
        {
            return match work {
                Expr::Closure { params, body, .. } if params.is_empty() => {
                    self.lower_spawn_via(body, Some(body), &[], "paco_rt_spawn_blocking")
                }
                _ => self.lower_spawn_via(work, None, &[work], "paco_rt_spawn_blocking"),
            };
        }
        if self.registry.function(name).is_none() && self.registry.find_enum_by_variant(name).is_some() {
            return self.lower_enum_variant_construction(name, args, expr);
        }
        if self.registry.function(name).is_some_and(is_builtin_grad) {
            return self.lower_grad(args, expr);
        }
        if self.registry.function(name).is_some_and(is_builtin_test_assert) {
            let kind = name.rsplit("::").next().unwrap_or(name);
            return self.lower_test_assert(kind, args, expr);
        }
        let callee = self.registry.function(name);
        let (target, symbolic, slots) = match callee {
            Some(callee) => {
                let own_args = self.own_generic_args(expr);
                let (key, slots) = self.instance_of(&[], Some(callee), &own_args);
                (CallTarget(self.instantiations.record(&self.registry.symbol(name), &key)), own_args, slots)
            }
            None => (CallTarget(self.registry.symbol(name)), Vec::new(), Vec::new()),
        };
        let lowered = self.lower_arguments(args, false);
        let mut args = self.hidden_values(&[], callee, &slots, &symbolic, &lowered);
        args.extend(lowered.into_iter().map(|(operand, _)| operand));
        let ty = self.type_of(expr);
        self.emit_call(target, args, ty)
    }

    fn lower_explicit_panic(&mut self, message: Option<&Expr>, call: &Expr) -> Operand {
        let message = match message {
            Some(message) => self.lower_message(message, call),
            None => Operand::Constant(Constant::Str("explicit panic".to_string())),
        };
        self.lower_panic(message);
        Operand::Constant(Constant::Unit)
    }

    fn lower_message(&mut self, message: &Expr, call: &Expr) -> Operand {
        self.lower_displayed(message, call).unwrap_or_else(|| self.panic_message(message))
    }

    fn lower_todo(&mut self, message: Option<&Expr>, call: &Expr) -> Operand {
        let text = |text: &str| Operand::Constant(Constant::Str(text.to_string()));
        let message = match message {
            Some(Expr::Literal(Literal::String(message), _)) => text(&format!("not implemented: {message}")),
            Some(message) => {
                let message = self.lower_message(message, call);
                self.concat_strings(vec![text("not implemented: "), message])
            }
            None => text("not implemented"),
        };
        self.lower_panic(message);
        Operand::Constant(Constant::Unit)
    }

    /// `grad(f, inputs)` becomes a call to `GRAD_PREFIX` + `f`'s instance
    /// with `f`'s own arguments; the autodiff transform expands it.
    fn lower_grad(&mut self, args: &[Expr], call_expr: &Expr) -> Operand {
        let [Expr::Ident(name, _), inputs] = args else { unreachable!("checked by the type checker") };
        let callee = self.registry.function(name).expect("`grad` names a function");
        let own_args = self.own_generic_args(&args[0]);
        let (key, slots) = self.instance_of(&[], Some(callee), &own_args);
        let target = self.instantiations.record(&self.registry.symbol(name), &key);
        let lowered: Vec<(Operand, Type)> = match (callee.params.len(), inputs) {
            (1, input) => vec![(self.lower_operand(input), self.type_of(input))],
            (_, Expr::Tuple(items, _)) => self.lower_operands(items),
            (_, tuple) => {
                let Type::Tuple(items) = self.type_of(tuple) else { unreachable!("checked by the type checker") };
                let place = self.lower_place(tuple);
                items
                    .into_iter()
                    .enumerate()
                    .map(|(index, ty)| {
                        let field = Place::Field { base: Box::new(place.clone()), field: index.to_string() };
                        (if self.is_copy(&ty) { Operand::Copy(field) } else { Operand::Move(field) }, ty)
                    })
                    .collect()
            }
        };
        let mut call_args = self.hidden_values(&[], Some(callee), &slots, &own_args, &lowered);
        call_args.extend(lowered.into_iter().map(|(operand, _)| operand));
        let ty = self.type_of(call_expr);
        self.emit_call(CallTarget(format!("{GRAD_PREFIX}{target}")), call_args, ty)
    }

    /// The call-site replacement for any of `stdlib::test`'s nine
    /// `#[builtin(name)]` assertion functions (`unit-testing`'s design.md):
    /// `kind` is the function's own bare name, one of `TEST_ASSERT_BUILTINS`.
    /// Always evaluates to `Unit`.
    fn lower_test_assert(&mut self, kind: &str, args: &[Expr], call_expr: &Expr) -> Operand {
        match kind {
            "assert" | "assert_true" | "assert_false" => {
                let (cond, message) = match args {
                    [cond] => (cond, None),
                    [cond, message] => (cond, Some(message)),
                    _ => unreachable!("checked by the type checker"),
                };
                self.lower_bool_assert(kind, cond, message, call_expr)
            }
            "assert_eq" | "assert_ne" => {
                let (left, right, message) = match args {
                    [left, right] => (left, right, None),
                    [left, right, message] => (left, right, Some(message)),
                    _ => unreachable!("checked by the type checker"),
                };
                self.lower_eq_assert(kind == "assert_ne", left, right, message, call_expr)
            }
            "assert_some" | "assert_none" | "assert_ok" | "assert_err" => {
                let (receiver, message) = match args {
                    [receiver] => (receiver, None),
                    [receiver, message] => (receiver, Some(message)),
                    _ => unreachable!("checked by the type checker"),
                };
                self.lower_option_result_assert(kind, receiver, message, call_expr)
            }
            _ => unreachable!("only `TEST_ASSERT_BUILTINS` names reach `lower_test_assert`"),
        }
    }

    /// `assert`/`assert_true`'s condition must hold, `assert_false`'s must
    /// not; either way, the failing side panics naming `cond`'s source text
    /// (and, when `cond` is itself a top-level `==`/`!=`, both operands'
    /// source text and values) and the passing side is a no-op.
    fn lower_bool_assert(&mut self, kind: &str, cond: &Expr, message: Option<&Expr>, call_expr: &Expr) -> Operand {
        let panic_on_true = kind == "assert_false";
        let cond_operand = if let Expr::Binary { op: op @ (BinaryOp::Eq | BinaryOp::Ne), left, right, .. } = cond {
            self.lower_eq_condition(*op == BinaryOp::Ne, left, right, call_expr)
        } else {
            self.lower_operand(cond)
        };
        let true_block = self.reserve_block();
        let false_block = self.reserve_block();
        self.finish_current(Terminator::SwitchInt {
            discriminant: cond_operand,
            targets: vec![(1, true_block)],
            otherwise: false_block,
        });
        let (panic_block, pass_block) =
            if panic_on_true { (true_block, false_block) } else { (false_block, true_block) };
        self.switch_to(panic_block);
        let text = self.expr_text(cond).unwrap_or_else(|| "<condition>".to_string());
        let mut parts = vec![Operand::Constant(Constant::Str(format!("assertion failed: {text}")))];
        if let Expr::Binary { op: BinaryOp::Eq | BinaryOp::Ne, left, right, .. } = cond {
            self.push_comparison_values(&mut parts, left, right);
        }
        let built = self.concat_strings(parts);
        let message = self.with_optional_message(built, message);
        self.at(expr_span(call_expr), |this| this.lower_panic(message));
        self.switch_to(pass_block);
        Operand::Constant(Constant::Unit)
    }

    /// `assert_eq`/`assert_ne`: the failing side panics naming both
    /// operands' source text and values.
    fn lower_eq_assert(
        &mut self,
        ne: bool,
        left: &Expr,
        right: &Expr,
        message: Option<&Expr>,
        call_expr: &Expr,
    ) -> Operand {
        let cond = self.lower_eq_condition(ne, left, right, call_expr);
        let pass_block = self.reserve_block();
        let fail_block = self.reserve_block();
        self.finish_current(Terminator::SwitchInt {
            discriminant: cond,
            targets: vec![(1, pass_block)],
            otherwise: fail_block,
        });
        self.switch_to(fail_block);
        let left_text = self.expr_text(left).unwrap_or_else(|| "<left>".to_string());
        let right_text = self.expr_text(right).unwrap_or_else(|| "<right>".to_string());
        let verb = if ne { "!=" } else { "==" };
        let mut parts =
            vec![Operand::Constant(Constant::Str(format!("assertion failed: `{left_text}` {verb} `{right_text}`")))];
        self.push_comparison_values(&mut parts, left, right);
        let built = self.concat_strings(parts);
        let message = self.with_optional_message(built, message);
        self.at(expr_span(call_expr), |this| this.lower_panic(message));
        self.switch_to(pass_block);
        Operand::Constant(Constant::Unit)
    }

    /// `left <op> right` where `op` is `==` (`ne` false) or `!=` (`ne`
    /// true): the same dispatch ordinary `==`/`!=` lowering uses (a
    /// primitive `BinOp`, or a struct's/enum's `eq` method), reimplemented
    /// here because neither operand's `Expr` is itself the `Binary` node
    /// the type checker inferred a type for (`assert_eq`/`assert_ne`'s
    /// operands are two separate call arguments, never wrapped in one).
    fn lower_eq_condition(&mut self, ne: bool, left: &Expr, right: &Expr, call_expr: &Expr) -> Operand {
        let op = if ne { BinaryOp::Ne } else { BinaryOp::Eq };
        if has_operator_methods(strip_borrow(&self.type_of(left))) {
            return self.lower_eq_method(ne, left, right, call_expr);
        }
        if matches!(strip_borrow(&self.type_of(left)), Type::Tuple(_)) {
            return self.lower_native_eq(ne, left, right);
        }
        let (mut left_operand, left_ty) = self.lower_compared(left);
        if has_effects(right) && matches!(left_operand, Operand::Copy(_)) {
            left_operand = self.freeze(left_operand, &left_ty);
        }
        let (right_operand, _) = self.lower_compared(right);
        let test = self.declare_local(None, Type::Bool, false);
        self.push(Statement::Assign(
            Place::Local(test),
            Rvalue::BinaryOp(lower_binary_op(op), left_operand, right_operand),
        ));
        Operand::Copy(Place::Local(test))
    }

    /// Appends ` (<left text> = <left value>, <right text> = <right
    /// value>)` to a failing comparison's message. Only ever reached on the
    /// failure path, after the branch condition is already decided — a
    /// second evaluation of `left`/`right`, correct for the side-effect-free
    /// operands an assertion almost always compares directly.
    /// ponytail: re-evaluates instead of reusing the branch's own operands;
    /// revisit if a real test calls something side-effecting inside
    /// `assert_eq`/`assert(x == y)`.
    fn push_comparison_values(&mut self, parts: &mut Vec<Operand>, left: &Expr, right: &Expr) {
        let left_text = self.expr_text(left).unwrap_or_else(|| "<left>".to_string());
        let right_text = self.expr_text(right).unwrap_or_else(|| "<right>".to_string());
        let left_val = self.describe_expr_value(left);
        let right_val = self.describe_expr_value(right);
        parts.push(Operand::Constant(Constant::Str(format!(" ({left_text} = "))));
        parts.push(left_val);
        parts.push(Operand::Constant(Constant::Str(format!(", {right_text} = "))));
        parts.push(right_val);
        parts.push(Operand::Constant(Constant::Str(")".to_string())));
    }

    /// `assert_some`/`assert_none`/`assert_ok`/`assert_err`: the failing
    /// side panics naming `receiver`'s source text and the variant it
    /// actually held (plus, for `assert_ok`/`assert_err`, that variant's
    /// payload value, per `specs/stdlib/test/spec.md`'s own scenario).
    fn lower_option_result_assert(
        &mut self,
        kind: &str,
        receiver: &Expr,
        message: Option<&Expr>,
        call_expr: &Expr,
    ) -> Operand {
        let receiver_ty = self.type_of(receiver);
        let Type::Enum(_, type_args) = strip_borrow(&receiver_ty) else { unreachable!("checked by the type checker") };
        let type_args = type_args.clone();
        let option_like = matches!(kind, "assert_some" | "assert_none");
        let expect_success = matches!(kind, "assert_some" | "assert_ok");
        let success = if option_like { "Some" } else { "Ok" };
        let failure = if option_like { "None" } else { "Err" };
        let success_index = self.variant_tag(&receiver_ty, success);
        let receiver_operand = self.lower_operand(receiver);
        let scrutinee = self.declare_local(None, receiver_ty.clone(), false);
        self.push(Statement::Assign(Place::Local(scrutinee), Rvalue::Use(receiver_operand)));
        let discriminant = self.declare_local(None, Type::Int(IntWidth::I64), false);
        self.push(Statement::Assign(Place::Local(discriminant), Rvalue::Discriminant(Place::Local(scrutinee))));
        let success_block = self.reserve_block();
        let failure_block = self.reserve_block();
        self.finish_current(Terminator::SwitchInt {
            discriminant: Operand::Copy(Place::Local(discriminant)),
            targets: vec![(i128::from(success_index), success_block)],
            otherwise: failure_block,
        });
        let (panic_block, pass_block, panic_variant) = if expect_success {
            (failure_block, success_block, failure)
        } else {
            (success_block, failure_block, success)
        };
        self.switch_to(panic_block);
        let text = self.expr_text(receiver).unwrap_or_else(|| "<expression>".to_string());
        let mut parts = vec![Operand::Constant(Constant::Str(format!(
            "assertion failed: `{text}` was `{panic_variant}`, expected `{success}`"
        )))];
        if matches!(kind, "assert_ok" | "assert_err") {
            let payload_ty = if expect_success { type_args[1].clone() } else { type_args[0].clone() };
            let payload = Place::VariantField {
                base: Box::new(Place::Local(scrutinee)),
                variant: panic_variant.to_string(),
                index: 0,
            };
            let payload_operand =
                if self.is_copy(&payload_ty) { Operand::Copy(payload) } else { Operand::Move(payload) };
            let described = self.describe_value(payload_operand, &payload_ty);
            parts.push(Operand::Constant(Constant::Str(": ".to_string())));
            parts.push(described);
        }
        let built = self.concat_strings(parts);
        let message = self.with_optional_message(built, message);
        self.at(expr_span(call_expr), |this| this.lower_panic(message));
        self.switch_to(pass_block);
        Operand::Constant(Constant::Unit)
    }

    /// A `string` operand for an already-lowered value: the primitive text
    /// `panic`/`print` already know how to render, or the type's bare name
    /// otherwise (no general `Display`-style formatting exists yet).
    fn describe_value(&mut self, operand: Operand, ty: &Type) -> Operand {
        match ty {
            Type::Int(_) | Type::Bool | Type::Char | Type::Float(_) => self.primitive_to_string(operand, ty),
            Type::String => operand,
            other => Operand::Constant(Constant::Str(format!("<{}>", paco_syntax::ast::written_name(&other.name())))),
        }
    }

    /// Same as [`Self::describe_value`], but lowers `expr` itself first —
    /// only for a value not already in hand as an `Operand` (see
    /// `push_comparison_values`'s own note on when this re-evaluates it).
    fn describe_expr_value(&mut self, expr: &Expr) -> Operand {
        let ty = self.type_of(expr);
        match strip_borrow(&ty) {
            Type::Int(_) | Type::Bool | Type::Char | Type::Float(_) | Type::String => {
                let ty = strip_borrow(&ty).clone();
                let operand = self.lower_operand(expr);
                self.describe_value(operand, &ty)
            }
            other => Operand::Constant(Constant::Str(format!("<{}>", paco_syntax::ast::written_name(&other.name())))),
        }
    }

    /// `message`'s raw source text (an already-typed sub-expression of a
    /// `stdlib::test` assertion call), if `paco-driver` recorded it.
    fn expr_text(&self, expr: &Expr) -> Option<String> {
        self.source_text.get(&expr_span(expr)).cloned()
    }

    /// Concatenates `parts` (`string` operands) left to right, the same
    /// `Rvalue::BinaryOp(BinOp::Add, ..)` a hand-written `"a" + b` already
    /// lowers to for two strings (codegen's own `paco_string_concat`).
    pub(super) fn concat_strings(&mut self, parts: Vec<Operand>) -> Operand {
        let mut iter = parts.into_iter();
        let Some(mut acc) = iter.next() else {
            return Operand::Constant(Constant::Str(String::new()));
        };
        for part in iter {
            let temp = self.declare_local(None, Type::String, false);
            self.push(Statement::Assign(Place::Local(temp), Rvalue::BinaryOp(BinOp::Add, acc, part)));
            acc = Operand::Move(Place::Local(temp));
        }
        acc
    }

    /// Appends an optional trailing user message (`assert_eq(a, b, "..")`)
    /// to an already-built failure `message`, converting it to `string`
    /// first via `panic_message`'s own non-`string`-to-`string` coercion.
    fn with_optional_message(&mut self, message: Operand, extra: Option<&Expr>) -> Operand {
        match extra {
            Some(extra) => {
                let extra = self.panic_message(extra);
                self.concat_strings(vec![message, Operand::Constant(Constant::Str(": ".to_string())), extra])
            }
            None => message,
        }
    }

    fn lower_comptime(&mut self, expr: &Expr, inner: &Expr) -> Operand {
        if self.in_comptime {
            return self.lower_operand(inner);
        }
        let key: ComptimeKey = (expr.node(), substitutions_key(self.substitutions));
        let ty = self.type_of(expr);
        if let Some(value) = self.instantiations.comptime_value(&key) {
            return self.materialize(&value);
        }
        let name = fresh_thunk_name("comptime");
        let mut body = self.outlined_lowerer(ty.clone());
        body.in_comptime = true;
        body.span = expr_span(inner);
        let captured: Vec<String> =
            self.free_variables(inner).iter().filter_map(|(_, local)| local.name.clone()).collect();
        if let Some(variable) = captured.first() {
            let message = format!("a `comptime` block cannot use the runtime variable `{variable}`");
            body.lower_panic(Operand::Constant(Constant::Str(message)));
            body.finish_current(Terminator::Unreachable);
        } else {
            let result = body.lower_operand(inner);
            body.finish_current(Terminator::Return(result));
        }
        self.outlined.append(&mut body.outlined);
        let (outlined, _) = body.into_body(self.profile, 0, ty.clone(), expr_span(expr));
        self.outlined.push((name.clone(), outlined));
        self.instantiations.record_comptime_site(ComptimeSite {
            name: name.clone(),
            key,
            span: expr_span(expr),
            ty: ty.clone(),
        });
        self.emit_call(CallTarget(name), Vec::new(), ty)
    }

    /// Builds `value` as ordinary MIR.
    fn materialize(&mut self, value: &ComptimeValue) -> Operand {
        match value {
            ComptimeValue::Scalar(constant) => Operand::Constant(constant.clone()),
            ComptimeValue::Record(ty, fields) | ComptimeValue::Variant(ty, _, fields) => {
                let variant = match value {
                    ComptimeValue::Variant(_, variant, _) => Some(variant.clone()),
                    _ => None,
                };
                let fields = fields.iter().map(|field| self.materialize(field)).collect();
                let temp = self.declare_local(None, ty.clone(), false);
                self.push(Statement::Assign(Place::Local(temp), Rvalue::Aggregate { ty: ty.clone(), variant, fields }));
                if self.is_copy(ty) { Operand::Copy(Place::Local(temp)) } else { Operand::Move(Place::Local(temp)) }
            }
            ComptimeValue::Slice(ty, items) => {
                let slice = self.declare_local(None, ty.clone(), false);
                let resume = self.reserve_block();
                self.finish_current(Terminator::Call {
                    target: CallTarget("slice_of_zeros".to_string()),
                    args: vec![Operand::Constant(Constant::Int(items.len() as i64, IntWidth::I64))],
                    destination: Some(Place::Local(slice)),
                    resume,
                });
                self.switch_to(resume);
                for (index, item) in items.iter().enumerate() {
                    let value = self.materialize(item);
                    let element = Place::Index {
                        base: Box::new(Place::Local(slice)),
                        index: Box::new(Operand::Constant(Constant::Int(index as i64, IntWidth::I64))),
                    };
                    self.push(Statement::Assign(element, Rvalue::Use(value)));
                }
                Operand::Move(Place::Local(slice))
            }
            ComptimeValue::Type(_) | ComptimeValue::Code(_) => {
                panic!("a `type` or `Code` value cannot be embedded in the compiled program")
            }
        }
    }

    fn lower_panic(&mut self, message: Operand) {
        let resume = self.reserve_block();
        self.finish_current(Terminator::Call {
            target: CallTarget(PANIC_SYMBOL.to_string()),
            args: vec![message],
            destination: None,
            resume,
        });
        self.switch_to(resume);
        self.terminate_and_abandon(Terminator::Unreachable);
    }

    fn panic_message(&mut self, arg: &Expr) -> Operand {
        let ty = self.type_of(arg);
        let operand = self.lower_operand(arg);
        match strip_borrow(&ty) {
            Type::String => operand,
            other => {
                let other = other.clone();
                self.primitive_to_string(operand, &other)
            }
        }
    }

    /// The text `print` and `panic` show for a value that has no text of its own: what
    /// its `display` returns. `None` for a primitive.
    fn lower_displayed(&mut self, arg: &Expr, call: &Expr) -> Option<Operand> {
        match strip_borrow(&self.type_of(arg)) {
            Type::Struct(..) | Type::Enum(..) | Type::Array(..) | Type::Slice(_) => {
                Some(self.lower_method_call_with(arg, "display", &[], call, false, Some(Type::String)))
            }
            Type::Tuple(items) if !items.is_empty() => Some(self.lower_native_display(arg)),
            _ => None,
        }
    }

    /// The text `print` shows for a primitive value.
    pub(super) fn primitive_to_string(&mut self, operand: Operand, ty: &Type) -> Operand {
        let (builtin, operand) = match ty {
            Type::Int(IntWidth::I64) => ("int_to_string", operand),
            Type::Int(IntWidth::U64) => ("uint_to_string", operand),
            Type::Int(width) => {
                let (builtin, target) = if width.is_signed() {
                    ("int_to_string", IntWidth::I64)
                } else {
                    ("uint_to_string", IntWidth::U64)
                };
                let wide = self.declare_local(None, Type::Int(target), false);
                self.push(Statement::Assign(Place::Local(wide), Rvalue::Cast { operand, target: Type::Int(target) }));
                (builtin, Operand::Copy(Place::Local(wide)))
            }
            Type::Bool => ("bool_to_string", operand),
            Type::Char => ("char_to_string", operand),
            Type::Float(_) => ("float_to_string", operand),
            // The operand never finishes, so this text is never read.
            Type::Never => return Operand::Constant(Constant::Str(String::new())),
            other => panic!("no text form is lowered for {other:?}"),
        };
        self.emit_call(CallTarget(builtin.to_string()), vec![operand], Type::String)
    }

    /// The condition of an `if` or `while`, or a guard, whose temporaries are
    /// dropped before what it decides on runs.
    fn lower_condition(&mut self, condition: &Expr) -> Operand {
        let before = self.temporaries.last().expect("lowering a body always has a scope open").len();
        let operand = self.lower_operand(condition);
        let owned = self.temporaries.last_mut().expect("lowering a body always has a scope open").split_off(before);
        if owned.is_empty() {
            return operand;
        }
        let operand = self.freeze(operand, &Type::Bool);
        owned.into_iter().rev().for_each(|local| self.drop_local(local));
        operand
    }

    fn lower_if(&mut self, condition: &Expr, then_branch: &Block, else_branch: Option<&Expr>, ty: Type) -> Operand {
        let cond = self.lower_condition(condition);
        let result = (!matches!(ty, Type::Unit)).then(|| self.declare_local(None, ty.clone(), false));

        let then_id = self.reserve_block();
        let else_id = self.reserve_block();
        let join_id = self.reserve_block();

        self.finish_current(Terminator::SwitchInt {
            discriminant: cond,
            targets: vec![(1, then_id)],
            otherwise: else_id,
        });

        self.switch_to(then_id);
        let then_value = self.lower_block(then_branch);
        if let Some(result) = result {
            self.push(Statement::Assign(Place::Local(result), Rvalue::Use(then_value)));
        }
        self.finish_current(Terminator::Goto(join_id));

        self.switch_to(else_id);
        let else_value = match else_branch {
            Some(expr) => self.lower_operand(expr),
            None => Operand::Constant(Constant::Unit),
        };
        if let Some(result) = result {
            self.push(Statement::Assign(Place::Local(result), Rvalue::Use(else_value)));
        }
        self.finish_current(Terminator::Goto(join_id));

        self.switch_to(join_id);
        match result {
            Some(local) if self.is_copy(&ty) => Operand::Copy(Place::Local(local)),
            Some(local) => Operand::Move(Place::Local(local)),
            None => Operand::Constant(Constant::Unit),
        }
    }

    fn lower_short_circuit(&mut self, and: bool, left: &Expr, right: &Expr) -> Operand {
        let result = self.declare_local(None, Type::Bool, false);
        let left = self.lower_operand(left);
        self.push(Statement::Assign(Place::Local(result), Rvalue::Use(left)));
        let right_id = self.reserve_block();
        let join_id = self.reserve_block();
        let (on_true, otherwise) = if and { (right_id, join_id) } else { (join_id, right_id) };
        self.finish_current(Terminator::SwitchInt {
            discriminant: Operand::Copy(Place::Local(result)),
            targets: vec![(1, on_true)],
            otherwise,
        });
        self.switch_to(right_id);
        let right = self.lower_operand(right);
        self.push(Statement::Assign(Place::Local(result), Rvalue::Use(right)));
        self.finish_current(Terminator::Goto(join_id));
        self.switch_to(join_id);
        Operand::Copy(Place::Local(result))
    }

    fn lower_while(&mut self, condition: &Expr, body: &Block) {
        let header_id = self.reserve_block();
        let body_id = self.reserve_block();
        let exit_id = self.reserve_block();

        self.finish_current(Terminator::Goto(header_id));
        self.switch_to(header_id);
        let cond = self.lower_condition(condition);
        self.finish_current(Terminator::SwitchInt {
            discriminant: cond,
            targets: vec![(1, body_id)],
            otherwise: exit_id,
        });

        self.switch_to(body_id);
        self.loops.push(LoopTargets {
            break_target: exit_id,
            continue_target: header_id,
            scope_depth: self.scopes.len(),
            result: None,
        });
        self.lower_block(body);
        self.loops.pop();
        self.finish_current(Terminator::Goto(header_id));

        self.switch_to(exit_id);
    }

    fn lower_loop(&mut self, body: &Block, ty: &Type) -> Operand {
        let header_id = self.reserve_block();
        let exit_id = self.reserve_block();
        let result = (!matches!(ty, Type::Unit | Type::Never)).then(|| self.declare_local(None, ty.clone(), false));

        self.finish_current(Terminator::Goto(header_id));
        self.switch_to(header_id);

        self.loops.push(LoopTargets {
            break_target: exit_id,
            continue_target: header_id,
            scope_depth: self.scopes.len(),
            result,
        });
        self.lower_block(body);
        self.loops.pop();
        self.finish_current(Terminator::Goto(header_id));

        self.switch_to(exit_id);
        // Without a `break` nothing reaches the exit, so no value is copied there.
        if matches!(ty, Type::Never) {
            self.dead = Some(exit_id);
        }
        match result {
            Some(local) if self.is_copy(ty) => Operand::Copy(Place::Local(local)),
            Some(local) => Operand::Move(Place::Local(local)),
            None => Operand::Constant(Constant::Unit),
        }
    }

    fn lower_match(&mut self, scrutinee: &Expr, arms: &[MatchArm], ty: Type) -> Operand {
        let mut scrutinee_ty = self.type_of(scrutinee);
        let mut scrutinee_place = self.lower_place(scrutinee);
        let mut borrowed = self.typed.borrowed_matches().get(scrutinee).copied();
        let on_self = self.borrowed_self(scrutinee);
        let is_self = on_self.is_some();
        if let Some(held) = on_self {
            scrutinee_place = held.place;
            scrutinee_ty = held.ty;
        }
        if is_self
            || self.typed.referent_matches().contains(scrutinee)
                && arms.iter().all(|arm| self.inspects(&arm.pattern, &scrutinee_ty) || !pattern_binds(&arm.pattern))
        {
            (scrutinee_place, scrutinee_ty, borrowed) = follow_borrows(scrutinee_place, scrutinee_ty, borrowed);
        }
        if matches!(scrutinee_ty, Type::Borrow { .. })
            || !arms.iter().all(|arm| arm.guard.is_none() && is_switchable_pattern(&arm.pattern))
        {
            return self.lower_match_chain(scrutinee_place, &scrutinee_ty, borrowed, arms, ty);
        }

        let result = (!matches!(ty, Type::Unit)).then(|| self.declare_local(None, ty.clone(), false));

        let arm_ids: Vec<BasicBlockId> = arms.iter().map(|_| self.reserve_block()).collect();
        let join_id = self.reserve_block();

        let discriminant = match &scrutinee_ty {
            Type::Enum(..) => {
                let temp = self.declare_local(None, Type::Int(IntWidth::I64), false);
                self.push(Statement::Assign(Place::Local(temp), Rvalue::Discriminant(scrutinee_place.clone())));
                Operand::Copy(Place::Local(temp))
            }
            _ => Operand::Copy(scrutinee_place.clone()),
        };

        let mut targets = Vec::new();
        let mut otherwise = None;
        for (arm, &arm_id) in arms.iter().zip(&arm_ids) {
            match &arm.pattern {
                Pat::Literal(Literal::Int(value), _) => targets.push((*value, arm_id)),
                Pat::Literal(Literal::Bool(value), _) => targets.push((if *value { 1 } else { 0 }, arm_id)),
                Pat::Enum { path, .. } => {
                    let variant_name = path.last().expect("enum pattern path is never empty");
                    targets.push((i128::from(self.variant_tag(&scrutinee_ty, variant_name)), arm_id));
                }
                _ => otherwise = Some(arm_id),
            }
        }
        let otherwise =
            otherwise.unwrap_or_else(|| arm_ids.last().copied().expect("a match always has at least one arm"));

        // With nothing to test, the value may be of a type that can't be switched on.
        self.finish_current(if targets.is_empty() {
            Terminator::Goto(otherwise)
        } else {
            Terminator::SwitchInt { discriminant, targets, otherwise }
        });

        for (arm, &arm_id) in arms.iter().zip(&arm_ids) {
            self.switch_to(arm_id);
            self.push_scope();
            self.bind_pattern_at(&arm.pattern, scrutinee_place.clone(), scrutinee_ty.clone(), false, borrowed);
            let value = self.lower_operand(&arm.body);
            if let Some(result) = result {
                self.push(Statement::Assign(Place::Local(result), Rvalue::Use(value)));
            }
            self.end_arm_scope();
            self.finish_current(Terminator::Goto(join_id));
        }

        self.switch_to(join_id);
        match result {
            Some(local) if self.is_copy(&ty) => Operand::Copy(Place::Local(local)),
            Some(local) => Operand::Move(Place::Local(local)),
            None => Operand::Constant(Constant::Unit),
        }
    }

    /// Lowers a `select` to one `paco_rt_select` call, which waits for an arm
    /// and moves its value, and a switch to the body of the arm it returns.
    /// What the arms wait for is evaluated once, in order, before the call;
    /// the temporaries that takes live until the `select` ends.
    fn lower_select(&mut self, arms: &[SelectArm], default: Option<&Block>, ty: Type) -> Operand {
        let result = (!matches!(ty, Type::Unit)).then(|| self.declare_local(None, ty.clone(), false));
        let join_id = self.reserve_block();

        self.push_scope();
        let mut channels = Vec::new();
        let mut timeout = None;
        for arm in arms {
            match self.lower_select_operation(arm) {
                SelectWait::Channel(channel) => channels.push((arm, channel)),
                SelectWait::Timeout(limit) => timeout = Some((&arm.body, limit)),
            }
        }

        let limit = match (default, &timeout) {
            (Some(_), _) => word(0),
            (None, Some((_, limit))) => limit.clone(),
            (None, None) => word(-1),
        };
        let (words, chosen) = self.call_select(channels.iter().map(|(_, channel)| channel), limit);
        let arm_ids: Vec<BasicBlockId> = channels.iter().map(|_| self.reserve_block()).collect();
        let none_id = self.reserve_block();
        self.finish_current(Terminator::SwitchInt {
            discriminant: Operand::Copy(Place::Local(chosen)),
            targets: arm_ids.iter().enumerate().map(|(index, &id)| (index as i128, id)).collect(),
            otherwise: none_id,
        });

        for (index, (arm, channel)) in channels.into_iter().enumerate() {
            self.switch_to(arm_ids[index]);
            self.push_scope();
            let status = Place::Field { base: Box::new(Place::Local(words)), field: (index * 3).to_string() };
            self.bind_select_result(arm, channel, Operand::Copy(status));
            self.lower_select_body(&arm.body, result, join_id);
        }
        self.switch_to(none_id);
        match default.or(timeout.map(|(body, _)| body)) {
            Some(body) => {
                self.push_scope();
                self.lower_select_body(body, result, join_id);
            }
            None => self.finish_current(Terminator::Unreachable),
        }

        self.switch_to(join_id);
        self.end_arm_scope();
        match result {
            Some(local) if self.is_copy(&ty) => Operand::Copy(Place::Local(local)),
            Some(local) => Operand::Move(Place::Local(local)),
            None => Operand::Constant(Constant::Unit),
        }
    }

    /// Lowers the body of the arm whose scope is open, and closes it.
    fn lower_select_body(&mut self, body: &Block, result: Option<Local>, join_id: BasicBlockId) {
        let value = self.lower_block(body);
        if let Some(result) = result {
            self.push(Statement::Assign(Place::Local(result), Rvalue::Use(value)));
        }
        self.end_arm_scope();
        self.finish_current(Terminator::Goto(join_id));
    }

    fn lower_select_operation(&mut self, arm: &SelectArm) -> SelectWait {
        let (channel, value, sends) = match arm.waits_for() {
            Some(SelectOperation::Timeout { limit }) => {
                let ty = self.type_of(limit);
                let limit = self.lower_operand(limit);
                let duration = self.declare_local(None, ty, false);
                self.push(Statement::Assign(Place::Local(duration), Rvalue::Use(limit)));
                let nanos = Place::Field { base: Box::new(Place::Local(duration)), field: "nanos".to_string() };
                return SelectWait::Timeout(Operand::Copy(nanos));
            }
            Some(SelectOperation::Recv { receiver }) => {
                let channel = self.lower_handle_receiver(receiver);
                let Type::Enum(_, args) = self.type_of(&arm.operation) else {
                    panic!("`recv` type-checks to a `Result`");
                };
                (channel, self.declare_local(None, args[0].clone(), false), false)
            }
            Some(SelectOperation::Send { sender, value }) => {
                let channel = self.lower_handle_receiver(sender);
                (channel, self.lower_select_value(value), true)
            }
            None => panic!("the type checker accepts no other select arm"),
        };
        // The `select` reads the handle, a word, without taking it.
        let (Operand::Copy(channel) | Operand::Move(channel)) = channel else {
            unreachable!("a channel's handle is never a constant");
        };
        let slot = self.address_of(channel, false);
        let handle = self.declare_local(None, Type::Int(IntWidth::I64), false);
        self.push(Statement::Assign(
            Place::Local(handle),
            Rvalue::Load { address: Operand::Copy(Place::Local(slot)), ty: Type::Int(IntWidth::I64) },
        ));
        let address = self.address_of(Place::Local(value), !sends);
        SelectWait::Channel(SelectChannel { handle, value, address, sends })
    }

    fn address_of(&mut self, place: Place, mutable: bool) -> Local {
        let address = self.declare_local(None, Type::Int(IntWidth::I64), false);
        self.push(Statement::Assign(Place::Local(address), Rvalue::Ref { mutable, place }));
        address
    }

    /// The local that holds what a `send` arm offers. A variable is offered in
    /// place, since it moves only if its arm runs; `offers_variable` in
    /// `paco-borrow` draws the same line.
    fn lower_select_value(&mut self, value: &Expr) -> Local {
        let ty = self.type_of(value);
        if matches!(value, Expr::Ident(..))
            && self.typed.coercion(value).is_none()
            && !self.opens_box(value)
            && !self.is_copy(&ty)
            && let Some(Captured { place: Place::Local(local), .. }) = self.try_resolve(value)
        {
            return local;
        }
        let rvalue = self.lower_rvalue(value);
        let local = self.declare_local(None, ty, false);
        self.push(Statement::Assign(Place::Local(local), rvalue));
        local
    }

    /// Calls `paco_rt_select` with three words for each arm: its kind, which
    /// the arm that runs has replaced by its status, its channel and its
    /// value's address. Returns the words and the index of the arm.
    fn call_select<'c>(
        &mut self,
        channels: impl ExactSizeIterator<Item = &'c SelectChannel>,
        limit: Operand,
    ) -> (Local, Local) {
        let count = channels.len();
        let i64_ty = Type::Int(IntWidth::I64);
        let words_ty = Type::Tuple(vec![i64_ty.clone(); count * 3]);
        let words = self.declare_local(None, if count == 0 { i64_ty.clone() } else { words_ty.clone() }, true);
        let fields: Vec<Operand> = channels
            .flat_map(|channel| {
                let kind = word(i64::from(channel.sends));
                [kind, Operand::Copy(Place::Local(channel.handle)), Operand::Copy(Place::Local(channel.address))]
            })
            .collect();
        let filled =
            if count == 0 { Rvalue::Use(word(0)) } else { Rvalue::Aggregate { ty: words_ty, variant: None, fields } };
        self.push(Statement::Assign(Place::Local(words), filled));
        let address = self.address_of(Place::Local(words), true);

        let chosen = self.declare_local(None, i64_ty, false);
        let resume = self.reserve_block();
        self.finish_current(Terminator::Call {
            target: CallTarget("paco_rt_select".to_string()),
            args: vec![Operand::Copy(Place::Local(address)), word(count as i64), limit],
            destination: Some(Place::Local(chosen)),
            resume,
        });
        self.switch_to(resume);
        (words, chosen)
    }

    /// Builds the `Result` of the arm that ran and binds it for its body.
    fn bind_select_result(&mut self, arm: &SelectArm, channel: SelectChannel, status: Operand) {
        let ty = self.type_of(&arm.operation);
        let (done, error) = if channel.sends {
            // The runtime has the value: queued, or dropped if the channel is closed.
            self.push(Statement::Forget(Place::Local(channel.value)));
            (Operand::Constant(Constant::Unit), "SendError")
        } else {
            (Operand::Move(Place::Local(channel.value)), "RecvError")
        };
        let error = self.lower_empty_error_struct(error);
        let Operand::Move(place) = self.lower_ffi_result(status, ty.clone(), done, error) else {
            unreachable!("a `Result` is built in a local of its own");
        };
        if let Some(binding) = &arm.binding {
            self.bind_pattern_at(binding, place, ty, false, None);
        }
    }

    /// Tests each arm in order, falling through to the next on a failed
    /// pattern or guard.
    fn lower_match_chain(
        &mut self,
        place: Place,
        scrutinee_ty: &Type,
        borrowed: Option<bool>,
        arms: &[MatchArm],
        ty: Type,
    ) -> Operand {
        let result = (!matches!(ty, Type::Unit)).then(|| self.declare_local(None, ty.clone(), false));
        let join_id = self.reserve_block();
        for arm in arms {
            let next = self.reserve_block();
            self.push_scope();
            self.lower_pattern_test(&arm.pattern, &place, scrutinee_ty, borrowed, next);
            let outer = std::mem::replace(&mut self.give_backs, arm.guard.is_some().then(Vec::new));
            self.bind_pattern_at(&arm.pattern, place.clone(), scrutinee_ty.clone(), false, borrowed);
            let give_backs = std::mem::replace(&mut self.give_backs, outer).unwrap_or_default();
            let rejected = arm.guard.as_ref().map(|guard| {
                let condition = self.lower_condition(guard);
                let rejected = self.reserve_block();
                self.branch_unless(condition, rejected);
                (rejected, self.scope_locals.last().expect("lowering a body always has a scope open").clone())
            });
            let value = self.lower_operand(&arm.body);
            if let Some(result) = result {
                self.push(Statement::Assign(Place::Local(result), Rvalue::Use(value)));
            }
            self.end_arm_scope();
            self.finish_current(Terminator::Goto(join_id));
            if let Some((rejected, bound)) = rejected {
                self.switch_to(rejected);
                self.give_back(give_backs);
                bound.into_iter().rev().for_each(|local| self.drop_local(local));
                self.finish_current(Terminator::Goto(next));
            }
            self.switch_to(next);
        }
        self.finish_current(Terminator::Unreachable);
        self.switch_to(join_id);
        match result {
            Some(local) if self.is_copy(&ty) => Operand::Copy(Place::Local(local)),
            Some(local) => Operand::Move(Place::Local(local)),
            None => Operand::Constant(Constant::Unit),
        }
    }

    fn end_arm_scope(&mut self) {
        let depth = self.scopes.len() - 1;
        self.drop_scopes_from(depth, &Operand::Constant(Constant::Unit));
        self.pop_scope();
    }

    fn branch_unless(&mut self, condition: Operand, fail: BasicBlockId) {
        let matched = self.reserve_block();
        self.finish_current(Terminator::SwitchInt {
            discriminant: condition,
            targets: vec![(0, fail)],
            otherwise: matched,
        });
        self.switch_to(matched);
    }

    fn compare_place(&mut self, op: BinOp, place: &Place, constant: Constant) -> Operand {
        let test = self.declare_local(None, Type::Bool, false);
        self.push(Statement::Assign(
            Place::Local(test),
            Rvalue::BinaryOp(op, Operand::Copy(place.clone()), Operand::Constant(constant)),
        ));
        Operand::Copy(Place::Local(test))
    }

    /// Continues in the current block only if `place` matches `pattern`;
    /// otherwise jumps to `fail`.
    /// `borrowed` is as for `bind_pattern_at`.
    fn lower_pattern_test(
        &mut self,
        pattern: &Pat,
        place: &Place,
        ty: &Type,
        borrowed: Option<bool>,
        fail: BasicBlockId,
    ) {
        if matches!(ty, Type::Borrow { .. }) && self.inspects(pattern, ty) {
            let (place, ty, borrowed) = follow_borrows(place.clone(), ty.clone(), borrowed);
            return self.lower_pattern_test(pattern, &place, &ty, borrowed, fail);
        }
        if let Some(variant) = self.unit_variant_pattern(pattern, ty) {
            return self.lower_pattern_test(&variant, place, ty, borrowed, fail);
        }
        match pattern {
            Pat::Wildcard(_) | Pat::Ident(_, _) | Pat::Splice(..) => {}
            Pat::Binding { pattern, .. } => self.lower_pattern_test(pattern, place, ty, borrowed, fail),
            Pat::Reference { pattern, .. } => {
                if borrowed.is_some() {
                    return self.lower_pattern_test(pattern, place, ty, None, fail);
                }
                let (referent, referent_ty) = deref_place(place, ty);
                self.lower_pattern_test(pattern, &referent, &referent_ty, None, fail)
            }
            Pat::Literal(literal, _) => {
                let test = self.compare_place(BinOp::Eq, place, lower_literal(literal, ty));
                self.branch_unless(test, fail);
            }
            Pat::Range { start, end, inclusive, .. } => {
                if let Pat::Literal(literal, _) = start.as_ref() {
                    let test = self.compare_place(BinOp::Ge, place, lower_literal(literal, ty));
                    self.branch_unless(test, fail);
                }
                if let Pat::Literal(literal, _) = end.as_ref() {
                    let op = if *inclusive { BinOp::Le } else { BinOp::Lt };
                    let test = self.compare_place(op, place, lower_literal(literal, ty));
                    self.branch_unless(test, fail);
                }
            }
            Pat::Tuple(patterns, _) => {
                if patterns.is_empty() && matches!(strip_borrow(ty), Type::Unit) {
                    return;
                }
                let Type::Tuple(items) = strip_borrow(ty) else {
                    panic!("tuple pattern against a non-tuple scrutinee")
                };
                for (index, (pattern, item_ty)) in patterns.iter().zip(items).enumerate() {
                    let field = Place::Field { base: Box::new(place.clone()), field: index.to_string() };
                    self.lower_pattern_test(pattern, &field, item_ty, borrowed, fail);
                }
            }
            Pat::Enum { .. } | Pat::Struct { .. } if matches!(strip_borrow(ty), Type::Enum(..)) => {
                let Type::Enum(enum_name, enum_args) = strip_borrow(ty) else { unreachable!("matched by the guard") };
                let (variant_name, fields) = self
                    .registry
                    .variant_pattern_fields(pattern, enum_name)
                    .unwrap_or_else(|| panic!("unknown field in a pattern of `{enum_name}`"));
                let tag = self.variant_tag(ty, variant_name);
                let discriminant = self.declare_local(None, Type::Int(IntWidth::I64), false);
                self.push(Statement::Assign(Place::Local(discriminant), Rvalue::Discriminant(place.clone())));
                let test =
                    self.compare_place(BinOp::Eq, &Place::Local(discriminant), Constant::Int(tag, IntWidth::I64));
                self.branch_unless(test, fail);
                for (field_index, field_pattern) in fields {
                    let field_place = Place::VariantField {
                        base: Box::new(place.clone()),
                        variant: variant_name.to_string(),
                        index: field_index,
                    };
                    let field_ty = self.registry.enum_variant_field_ty(enum_name, enum_args, variant_name, field_index);
                    self.lower_pattern_test(field_pattern, &field_place, &field_ty, borrowed, fail);
                }
            }
            Pat::Or(alternatives, _) => self.lower_or_pattern_test(alternatives, place, ty, borrowed, fail),
            Pat::Enum { .. } => panic!("enum pattern against a non-enum scrutinee"),
            Pat::Struct { fields, .. } => {
                let Type::Struct(name, args) = strip_borrow(ty) else {
                    panic!("struct pattern against a non-struct scrutinee")
                };
                for (field, pattern) in fields {
                    let field_ty = self.registry.struct_field_ty(name, args, field);
                    let field_place = Place::Field { base: Box::new(place.clone()), field: field.clone() };
                    self.lower_pattern_test(pattern, &field_place, &field_ty, borrowed, fail);
                }
            }
        }
    }

    /// Tests each alternative in turn, jumping to `fail` when none matches.
    /// Which one matched is kept in `or_choices` for `bind_or_pattern`, so
    /// nothing is moved out of `place` until the whole pattern has matched.
    fn lower_or_pattern_test(
        &mut self,
        alternatives: &[Pat],
        place: &Place,
        ty: &Type,
        borrowed: Option<bool>,
        fail: BasicBlockId,
    ) {
        let matched = self.reserve_block();
        let choice = self.declare_local(None, Type::Int(IntWidth::I64), false);
        self.or_choices.insert(&alternatives[0], choice);
        for (index, alternative) in alternatives.iter().enumerate() {
            let next = self.reserve_block();
            self.lower_pattern_test(alternative, place, ty, borrowed, next);
            self.push(Statement::Assign(
                Place::Local(choice),
                Rvalue::Use(Operand::Constant(Constant::Int(index as i64, IntWidth::I64))),
            ));
            self.finish_current(Terminator::Goto(matched));
            self.switch_to(next);
        }
        self.finish_current(Terminator::Goto(fail));
        self.switch_to(matched);
    }

    /// Binds what the alternative `lower_or_pattern_test` chose names, in
    /// locals all the alternatives share.
    fn bind_or_pattern(&mut self, alternatives: &[Pat], place: Place, ty: Type, mutable: bool, borrowed: Option<bool>) {
        if !alternatives.iter().any(pattern_binds) {
            return;
        }
        let choice = *self.or_choices.get(&alternatives[0]).expect("an or-pattern is tested before it binds");
        let (blocks, join) = self.switch_on_choice(choice, alternatives.len());
        let mut shared: Vec<(LocalId, Local)> = Vec::new();
        let mut returned = Vec::new();
        for (alternative, block) in alternatives.iter().zip(blocks) {
            self.switch_to(block);
            let outer = self.give_backs.take();
            self.give_backs = outer.is_some().then(Vec::new);
            self.push_scope();
            self.bind_pattern_at(alternative, place.clone(), ty.clone(), mutable, borrowed);
            let bound = self.pop_scope();
            if shared.is_empty() {
                let mut ids: Vec<&LocalId> = bound.keys().collect();
                ids.sort();
                for id in ids {
                    let decl = self.locals[bound[id].0 as usize].clone();
                    shared.push((*id, self.declare_local(decl.name, decl.ty, mutable)));
                }
            }
            let mut give_backs = std::mem::replace(&mut self.give_backs, outer).unwrap_or_default();
            for (id, target) in &shared {
                let source = Place::Local(bound[id]);
                let operand = if self.is_copy(&self.locals[target.0 as usize].ty) {
                    Operand::Copy(source)
                } else {
                    give_backs.push(GiveBack::Value { place: source.clone(), local: *target });
                    Operand::Move(source)
                };
                self.push(Statement::Assign(Place::Local(*target), Rvalue::Use(operand)));
            }
            returned.push(give_backs);
            self.finish_current(Terminator::Goto(join));
        }
        self.switch_to(join);
        for (id, local) in shared {
            self.bind(id, local);
        }
        if let Some(give_backs) = &mut self.give_backs {
            give_backs.push(GiveBack::Chosen { choice, alternatives: returned });
        }
    }

    /// One block for each of the `count` alternatives `choice` selects from,
    /// and the block they join at.
    fn switch_on_choice(&mut self, choice: Local, count: usize) -> (Vec<BasicBlockId>, BasicBlockId) {
        let blocks: Vec<BasicBlockId> = (0..count).map(|_| self.reserve_block()).collect();
        let join = self.reserve_block();
        let (last, rest) = blocks.split_last().expect("an or-pattern has alternatives");
        self.finish_current(Terminator::SwitchInt {
            discriminant: Operand::Copy(Place::Local(choice)),
            targets: rest.iter().enumerate().map(|(index, block)| (index as i128, *block)).collect(),
            otherwise: *last,
        });
        (blocks, join)
    }

    /// Moves what a rejected arm bound back where it came from, so the next
    /// arm finds the scrutinee whole.
    fn give_back(&mut self, give_backs: Vec<GiveBack>) {
        for step in give_backs.into_iter().rev() {
            match step {
                GiveBack::Value { place, local } => {
                    self.push(Statement::Assign(place, Rvalue::Use(Operand::Move(Place::Local(local)))));
                }
                GiveBack::Chosen { choice, alternatives } => {
                    let (blocks, join) = self.switch_on_choice(choice, alternatives.len());
                    for (steps, block) in alternatives.into_iter().zip(blocks) {
                        self.switch_to(block);
                        self.give_back(steps);
                        self.finish_current(Terminator::Goto(join));
                    }
                    self.switch_to(join);
                }
            }
        }
    }

    /// A bare identifier naming a variant of the scrutinee's enum is that
    /// variant, not a binding.
    fn unit_variant_pattern(&self, pattern: &Pat, ty: &Type) -> Option<Pat> {
        let (Pat::Ident(name, span), Type::Enum(enum_name, _)) = (pattern, strip_borrow(ty)) else {
            return None;
        };
        self.registry.variant_index(enum_name, name)?;
        Some(Pat::Enum { path: vec![name.clone()], fields: Vec::new(), span: *span })
    }

    /// Whether `pattern` looks inside a value of type `ty`, borrowed or not,
    /// rather than naming it: the type checker's choice.
    fn inspects(&self, pattern: &Pat, ty: &Type) -> bool {
        match pattern {
            Pat::Ident(..) => self.unit_variant_pattern(pattern, ty).is_some(),
            Pat::Wildcard(_) | Pat::Reference { .. } | Pat::Splice(..) => false,
            Pat::Binding { pattern, .. } => self.inspects(pattern, ty),
            Pat::Or(alternatives, _) => alternatives.iter().any(|alternative| self.inspects(alternative, ty)),
            Pat::Literal(..) | Pat::Range { .. } | Pat::Enum { .. } | Pat::Struct { .. } | Pat::Tuple(..) => true,
        }
    }

    /// Binds what `pattern` names in the `ty` at `place`. `borrowed` is set
    /// when the match reached `place` through a borrow, to that borrow's
    /// mutability: each name is then bound to a borrow of its part.
    fn bind_pattern_at(&mut self, pattern: &Pat, place: Place, ty: Type, mutable: bool, borrowed: Option<bool>) {
        if self.unit_variant_pattern(pattern, &ty).is_some() {
            return;
        }
        // The parts `name @ pattern` reads are copied before the whole moves.
        if let Pat::Binding { pattern: inner, .. } = pattern {
            self.bind_pattern_at(inner, place.clone(), ty.clone(), mutable, borrowed);
        }
        if let Pat::Ident(name, _) | Pat::Binding { name, .. } = pattern {
            let (bound_ty, value) = match borrowed {
                Some(mutable) => {
                    (Type::Borrow { mutable, ty: Box::new(ty.clone()) }, Rvalue::Ref { mutable, place: place.clone() })
                }
                None => (ty.clone(), Rvalue::Use(self.binding_operand(place.clone(), &ty))),
            };
            let local = self.declare_local(Some(name.clone()), bound_ty, mutable);
            if let (Rvalue::Use(Operand::Move(place)), Some(give_backs)) = (&value, &mut self.give_backs) {
                give_backs.push(GiveBack::Value { place: place.clone(), local });
            }
            self.push(Statement::Assign(Place::Local(local), value));
            self.bind(self.binding_id(pattern), local);
        }
        let (place, ty, borrowed) = if matches!(ty, Type::Borrow { .. }) && self.inspects(pattern, &ty) {
            follow_borrows(place, ty, borrowed)
        } else {
            (place, ty, borrowed)
        };
        match pattern {
            Pat::Tuple(patterns, _) => {
                if patterns.is_empty() && matches!(strip_borrow(&ty), Type::Unit) {
                    return;
                }
                let Type::Tuple(items) = strip_borrow(&ty).clone() else {
                    panic!("tuple pattern against a non-tuple value")
                };
                for (index, (pattern, item_ty)) in patterns.iter().zip(items).enumerate() {
                    let field = Place::Field { base: Box::new(place.clone()), field: index.to_string() };
                    self.bind_pattern_at(pattern, field, item_ty, mutable, borrowed);
                }
            }
            Pat::Enum { .. } | Pat::Struct { .. } if matches!(strip_borrow(&ty), Type::Enum(..)) => {
                let Type::Enum(enum_name, enum_args) = strip_borrow(&ty).clone() else {
                    unreachable!("matched by the guard")
                };
                let (variant_name, fields) = self
                    .registry
                    .variant_pattern_fields(pattern, &enum_name)
                    .unwrap_or_else(|| panic!("unknown field in a pattern of `{enum_name}`"));
                for (index, field_pattern) in fields {
                    let field_place =
                        Place::VariantField { base: Box::new(place.clone()), variant: variant_name.to_string(), index };
                    let field_ty = self.registry.enum_variant_field_ty(&enum_name, &enum_args, variant_name, index);
                    self.bind_pattern_at(field_pattern, field_place, field_ty, mutable, borrowed);
                }
            }
            Pat::Reference { pattern: inner, .. } => {
                if borrowed.is_some() {
                    return self.bind_pattern_at(inner, place, ty, mutable, None);
                }
                let (referent, referent_ty) = deref_place(&place, &ty);
                self.bind_pattern_at(inner, referent, referent_ty, mutable, None)
            }
            Pat::Or(alternatives, _) => self.bind_or_pattern(alternatives, place, ty, mutable, borrowed),
            Pat::Ident(..)
            | Pat::Binding { .. }
            | Pat::Wildcard(_)
            | Pat::Literal(_, _)
            | Pat::Range { .. }
            | Pat::Splice(..) => {}
            Pat::Enum { .. } => panic!("enum pattern against a non-enum value"),
            Pat::Struct { fields, .. } => {
                let Type::Struct(name, args) = strip_borrow(&ty).clone() else {
                    panic!("struct pattern against a non-struct value")
                };
                for (field, pattern) in fields {
                    let field_ty = self.registry.struct_field_ty(&name, &args, field);
                    let field_place = Place::Field { base: Box::new(place.clone()), field: field.clone() };
                    self.bind_pattern_at(pattern, field_place, field_ty, mutable, borrowed);
                }
            }
        }
    }

    /// How a by-value binding takes `place`: a move, which codegen turns
    /// into taking a field or payload out of an owned local, unless the type
    /// is `Copy`.
    fn binding_operand(&self, place: Place, ty: &Type) -> Operand {
        if self.is_copy(ty) { Operand::Copy(place) } else { Operand::Move(place) }
    }

    fn place_as_local_alias(&mut self, place: Place, ty: Type) -> Local {
        match place {
            Place::Local(local) => local,
            projected => {
                let temp = self.declare_local(None, ty, false);
                self.push(Statement::Assign(Place::Local(temp), Rvalue::Use(Operand::Move(projected))));
                temp
            }
        }
    }

    /// What the built-in `Box` type `ty` holds, if it is one.
    fn boxed<'t>(&self, ty: &'t Type) -> Option<&'t Type> {
        crate::glue::boxed(ty, self.layouts)
    }

    /// Whether `expr` is used here as what its boxes hold.
    fn opens_box(&self, expr: &Expr) -> bool {
        self.typed.see_through(expr).is_some() && self.unopened != expr.node()
    }

    /// The place `expr`, a `Box` itself, is in, through a `self` taken by
    /// borrow.
    fn lower_box_place(&mut self, expr: &Expr) -> Place {
        match self.borrowed_self(expr) {
            Some(local) => {
                let ty = self.type_of(expr);
                Place::Deref { address: Box::new(Operand::Copy(local.place)), ty }
            }
            None => self.lower_place(expr),
        }
    }

    /// The place `expr`'s boxes lead to: the value they hold, or, for a
    /// borrow of them, the pointer to it, which is a borrow of the value.
    fn lower_opened(&mut self, expr: &Expr) -> Place {
        let typed = self.typed;
        let boxes = typed.see_through(expr).map_or(0, |seen| seen.boxes);
        let outer = std::mem::replace(&mut self.unopened, expr.node());
        let mut ty = self.type_of(expr);
        let mut place = self.lower_box_place(expr);
        self.unopened = outer;
        for _ in 0..boxes {
            if let Type::Borrow { ty: owner, .. } = &ty
                && let Type::Struct(name, args) = owner.as_ref()
                && self.is_counted(name)
            {
                let opened = Type::Borrow { mutable: false, ty: Box::new(args[0].clone()) };
                let handle =
                    Operand::Copy(Place::Deref { address: Box::new(Operand::Copy(place)), ty: owner.as_ref().clone() });
                let value = self.cell_call("value", vec![handle], opened.clone());
                let (Operand::Copy(value) | Operand::Move(value)) = value else { panic!("a borrow is a place") };
                place = value;
                ty = opened;
                continue;
            }
            let (held, opened) = match &ty {
                Type::Borrow { mutable, ty } => {
                    let held = self.boxed(ty).expect("the type checker found a `Box`").clone();
                    (held.clone(), Type::Borrow { mutable: *mutable, ty: Box::new(held) })
                }
                ty => {
                    let held = self.boxed(ty).expect("the type checker found a `Box`").clone();
                    (held.clone(), held)
                }
            };
            debug_assert!(held != Type::Unknown);
            if crate::is_view(&opened) {
                // Compiled code holds a `&[]T` as the pair itself, so the
                // pointer in the box cannot be read as one.
                let Type::Borrow { ty: owner, .. } = &ty else { unreachable!("a view opens a borrow") };
                let owner = Place::Deref { address: Box::new(Operand::Copy(place)), ty: owner.as_ref().clone() };
                let held = Place::Deref { address: Box::new(Operand::Copy(owner)), ty: held };
                let view = self.declare_local(None, opened.clone(), false);
                self.push(Statement::Assign(Place::Local(view), Rvalue::Ref { place: held, mutable: false }));
                place = Place::Local(view);
                ty = opened;
                continue;
            }
            place = Place::Deref { address: Box::new(Operand::Copy(place)), ty: opened.clone() };
            ty = opened;
        }
        place
    }

    fn lower_place(&mut self, expr: &Expr) -> Place {
        // A place in the source has a location even when its type is `Never`.
        let is_place = matches!(expr, Expr::Ident(..) | Expr::Field { .. } | Expr::Index { .. } | Expr::Unary { .. });
        if !is_place && self.type_of(expr) == Type::Never {
            self.lower_operand(expr);
            return Place::Local(self.declare_local(None, Type::Never, false));
        }
        self.at(expr_span(expr), |this| this.lower_place_at(expr))
    }

    /// `target = value` or `target op= value`: evaluates the target's
    /// sub-expressions, then the value, then locates the target and stores.
    /// Locating it last makes a reallocation the value causes visible.
    fn lower_assign_expr(&mut self, target: &Expr, value: &Expr, compound: bool) -> Operand {
        let (place, rvalue) = if compound {
            self.lower_compound_assign(target, value)
        } else {
            self.evaluate_place_operands(target, has_effects(value));
            let rvalue = self.lower_rvalue(value);
            (self.lower_target(target), rvalue)
        };
        let span = if matches!(place, Place::Index { .. }) { expr_span(target) } else { expr_span(value) };
        self.at(span, |this| this.push(Statement::Assign(place, rvalue)));
        Operand::Constant(Constant::Unit)
    }

    /// The place an assignment to `target` writes. That of a `self` taken by
    /// `&mut` is what it points to.
    fn lower_target(&mut self, target: &Expr) -> Place {
        if let Expr::Ident(name, _) = target
            && name == "self"
            && let Some(Captured { place, ty: Type::Borrow { mutable: true, ty }, .. }) = self.try_resolve(target)
        {
            return Place::Deref { address: Box::new(Operand::Copy(place)), ty: *ty };
        }
        self.lower_place(target)
    }

    /// `target op= rhs`: the target's sub-expressions, `rhs`, and only then
    /// the target, located once; `value` (`target op rhs`) reads it through
    /// its `left` copy of `target`.
    fn lower_compound_assign(&mut self, target: &Expr, value: &Expr) -> (Place, Rvalue) {
        let Expr::Binary { left, right, .. } = value else {
            panic!("a compound assignment's value is `target op rhs`")
        };
        let effects = has_effects(right);
        self.evaluate_place_operands(target, effects);
        if effects {
            self.evaluate_now(right);
        }
        let place = self.lower_target(target);
        let key = left.as_ref();
        self.evaluated_places.insert(key, place.clone());
        let rvalue = self.lower_rvalue(value);
        self.evaluated_places.remove(key);
        (place, rvalue)
    }

    /// Evaluates `expr` into a temporary that the next `lower_operand` of
    /// the same expression reads.
    fn evaluate_now(&mut self, expr: &Expr) {
        let ty = self.type_of(expr);
        if matches!(ty, Type::Unit | Type::Never) {
            return;
        }
        let operand = self.lower_operand(expr);
        let temp = self.declare_local(None, ty, false);
        self.push(Statement::Assign(Place::Local(temp), Rvalue::Use(operand)));
        self.evaluated.insert(expr, temp);
    }

    /// Evaluates the operands of the place `expr` (each index, a call its
    /// base starts from, a dereferenced pointer) without locating it, so
    /// that lowering `expr` later finds the element as it is by then.
    /// `effects` says whether anything that runs in between may write.
    fn evaluate_place_operands(&mut self, expr: &Expr, effects: bool) {
        // The left side of `place op= value` is the place, already evaluated.
        if self.evaluated_places.contains_key(expr) {
            return;
        }
        match expr {
            Expr::Ident(..) => {}
            Expr::Field { base, .. } => self.evaluate_place_operands(base, effects),
            Expr::Index { base, index, .. } => {
                self.evaluate_place_operands(base, effects);
                for operand in index {
                    if !matches!(operand, Expr::Literal(..)) && (effects || !matches!(operand, Expr::Ident(..))) {
                        self.evaluate_now(operand);
                    }
                }
            }
            Expr::Unary { op: AstUnOp::Deref, expr: pointer, .. } if self.boxed(&self.type_of(pointer)).is_some() => {
                self.evaluate_place_operands(pointer, effects)
            }
            Expr::Unary { op: AstUnOp::Deref, expr: pointer, .. } => {
                if effects || has_effects(pointer) {
                    self.evaluate_now(pointer);
                }
            }
            _ => {
                let place = self.lower_place(expr);
                self.evaluated_places.insert(expr, place);
            }
        }
    }

    fn lower_place_at(&mut self, expr: &Expr) -> Place {
        if let Some(place) = self.evaluated_places.get(expr) {
            return place.clone();
        }
        if let Some(local) = self.evaluated.remove(expr) {
            return Place::Local(local);
        }
        if self.opens_box(expr) {
            return self.lower_opened(expr);
        }
        match expr {
            Expr::Ident(name, _) => match self.try_resolve(expr) {
                Some(local) => local.place,
                None if self.substitutions.contains_key(name) => match self.lower_const_generic(name) {
                    Some(Operand::Copy(place) | Operand::Move(place)) => place,
                    other => {
                        let ty = self.type_of(expr);
                        let temp = self.declare_local(None, ty, false);
                        let operand = other.unwrap_or_else(|| panic!("`{name}` is not a const generic parameter"));
                        self.push(Statement::Assign(Place::Local(temp), Rvalue::Use(operand)));
                        Place::Local(temp)
                    }
                },
                None => {
                    let operand = self.lower_ident(name, expr);
                    let ty = self.type_of(expr);
                    let temp = self.declare_local(None, ty, false);
                    self.push(Statement::Assign(Place::Local(temp), Rvalue::Use(operand)));
                    Place::Local(temp)
                }
            },
            Expr::Field { base, field, .. } => {
                Place::Field { base: Box::new(self.lower_projection_base(base)), field: field.clone() }
            }
            Expr::Index { base, index, .. } if index.len() > 1 => {
                let address = self.lower_index_dispatch_address(expr, base, index);
                let ty = self.type_of(expr);
                Place::Deref { address: Box::new(address), ty }
            }
            Expr::Index { base, index, .. } => {
                let base_ty = self.type_of(base);
                if slice_elem_ty(&base_ty).is_some() {
                    let base_place = self.lower_projection_base(base);
                    let index_operand = self.lower_operand(&index[0]);
                    Place::Index { base: Box::new(base_place), index: Box::new(index_operand) }
                } else {
                    let address = self.lower_index_dispatch_address(expr, base, index);
                    let ty = self.type_of(expr);
                    Place::Deref { address: Box::new(address), ty }
                }
            }
            Expr::Call { .. } => match self.lower_call(expr) {
                Operand::Copy(place) | Operand::Move(place) => place,
                // The call returns `()`, or lowering already knows its value.
                value @ Operand::Constant(_) => {
                    let ty = self.type_of(expr);
                    let temp = Place::Local(self.declare_local(None, ty.clone(), false));
                    if ty != Type::Unit {
                        self.push(Statement::Assign(temp.clone(), Rvalue::Use(value)));
                    }
                    temp
                }
            },
            Expr::Unary { op: AstUnOp::Deref, expr: inner, .. } if self.boxed(&self.type_of(inner)).is_some() => {
                let ty = self.type_of(expr);
                Place::Deref { address: Box::new(Operand::Copy(self.lower_box_place(inner))), ty }
            }
            Expr::Unary { op: AstUnOp::Deref, expr: inner, .. } => {
                let (Type::RawPointer { ty, .. } | Type::Borrow { ty, .. }) = self.type_of(inner) else {
                    panic!("`*` applied to a non-pointer type reached MIR lowering");
                };
                let address = self.lower_operand(inner);
                Place::Deref { address: Box::new(address), ty: *ty }
            }
            _ => {
                let rvalue = self.lower_rvalue(expr);
                let ty = self.type_of(expr);
                let temp = self.declare_local(None, ty, false);
                self.push(Statement::Assign(Place::Local(temp), rvalue));
                Place::Local(temp)
            }
        }
    }

    /// `&borrowed` where `borrowed` is a range of a slice, `buf[a..b]`.
    fn lower_subslice(&mut self, borrowed: &Expr) -> Option<Rvalue> {
        let Expr::Index { base, index, .. } = borrowed else { return None };
        let [range] = index.as_slice() else { return None };
        slice_elem_ty(&self.type_of(base))?;
        paco_types::range_bound(&self.type_of(range))?;
        let place = self.lower_projection_base(base);
        let range = self.lower_place(range);
        let bound =
            |field: &str| Operand::Copy(Place::Field { base: Box::new(range.clone()), field: field.to_string() });
        Some(Rvalue::Subslice { place, start: bound("start"), end: bound("end") })
    }

    /// Reads `operand` into a fresh local now, so its value is fixed before a
    /// later sibling operand runs. A constant and a compiler temporary, which
    /// nothing in the source can write, are already fixed.
    fn freeze(&mut self, operand: Operand, ty: &Type) -> Operand {
        let (place, copy) = match &operand {
            Operand::Copy(place) => (place, true),
            Operand::Move(place) => (place, false),
            Operand::Constant(_) => return operand,
        };
        if matches!(ty, Type::Unit | Type::Never)
            || matches!(place, Place::Local(local) if self.locals[local.0 as usize].name.is_none())
        {
            return operand;
        }
        let temp = self.declare_local(None, ty.clone(), false);
        self.push(Statement::Assign(Place::Local(temp), Rvalue::Use(operand)));
        if copy { Operand::Copy(Place::Local(temp)) } else { Operand::Move(Place::Local(temp)) }
    }

    /// Lowers sibling operands left to right, fixing the value of each one
    /// that a later one could still change.
    fn lower_operands<'e>(&mut self, exprs: impl IntoIterator<Item = &'e Expr>) -> Vec<(Operand, Type)> {
        let exprs: Vec<&Expr> = exprs.into_iter().collect();
        let mut lowered = Vec::with_capacity(exprs.len());
        for (index, expr) in exprs.iter().enumerate() {
            let ty = self.type_of(expr);
            let operand = self.lower_operand(expr);
            let operand = if exprs[index + 1..].iter().any(|later| has_effects(later)) {
                self.freeze(operand, &ty)
            } else {
                operand
            };
            lowered.push((operand, ty));
        }
        lowered
    }

    /// The operands of `lower_operands`, without their types.
    fn lower_operand_values<'e>(&mut self, exprs: impl IntoIterator<Item = &'e Expr>) -> Vec<Operand> {
        self.lower_operands(exprs).into_iter().map(|(operand, _)| operand).collect()
    }

    /// Lowers a call's arguments left to right; `borrow_args` passes each by
    /// reference, as an operator method taking `&Self` receives its operand.
    fn lower_arguments(&mut self, args: &[Expr], borrow_args: bool) -> Vec<(Operand, Type)> {
        if !borrow_args {
            return self.lower_operands(args);
        }
        let mut lowered = Vec::with_capacity(args.len());
        for arg in args {
            let borrow_ty = Type::Borrow { mutable: false, ty: Box::new(self.type_of(arg)) };
            let place = self.lower_place(arg);
            let temp = self.declare_local(None, borrow_ty.clone(), false);
            self.push(Statement::Assign(Place::Local(temp), Rvalue::Ref { mutable: false, place }));
            lowered.push((Operand::Copy(Place::Local(temp)), borrow_ty));
        }
        lowered
    }

    /// Lowers the receiver of a method that takes it by borrow.
    fn lower_receiver(&mut self, receiver: &Expr) -> Operand {
        match self.borrowed_self(receiver) {
            Some(held) => Operand::Copy(held.place),
            None => {
                let ty = self.type_of(receiver);
                // An aggregate operand is its own address; that of a
                // pointer-sized handle or a number has to be taken.
                if !is_scalar(&ty) && !matches!(&ty, Type::Struct(name, _) if !self.layouts.has_struct(name)) {
                    return self.lower_operand(receiver);
                }
                let place = self.lower_place(receiver);
                let borrow = self.declare_local(None, Type::Borrow { mutable: true, ty: Box::new(ty) }, false);
                self.push(Statement::Assign(Place::Local(borrow), Rvalue::Ref { mutable: true, place }));
                Operand::Copy(Place::Local(borrow))
            }
        }
    }

    /// Reports `receiver`, which a method borrows, when it is a field of a
    /// packed struct. Lowering passes it without an `Rvalue::Ref`, where
    /// `packed::check_borrows` would find the borrow.
    fn check_receiver_alignment(&self, receiver: &Expr) {
        let mut part = receiver;
        let mut path = Vec::new();
        while let Expr::Field { base, field, .. } = part {
            path.insert(0, field.as_str());
            let mut holder = self.type_of(base);
            let mut behind_pointer = false;
            while let Some(inner) = crate::packed::pointee(&holder) {
                holder = inner.clone();
                behind_pointer = true;
            }
            if let Type::Struct(owner, _) = &holder
                && self.layouts.is_packed(owner)
            {
                let ty = self.type_of(receiver);
                let align = self.layouts.align_of(&ty);
                if align > 1 {
                    let error = crate::packed::misaligned(expr_span(receiver), owner, &path.join("."), &ty, align);
                    self.instantiations.misaligned.borrow_mut().push(error);
                }
                return;
            }
            if behind_pointer {
                return;
            }
            part = base;
        }
    }

    /// Lowers a method call's receiver, then its arguments. A receiver the
    /// method takes by `&mut` is located after the arguments, where its
    /// borrow starts; only its operands run before them.
    fn lower_receiver_and_arguments(
        &mut self,
        receiver: &Expr,
        receiver_ty: Type,
        function: Option<&FnDecl>,
        args: &[Expr],
        borrow_args: bool,
    ) -> Vec<(Operand, Type)> {
        let self_param = function.and_then(|function| function.params.first()).map(|param| &param.ty);
        let effects = args.iter().any(has_effects);
        // `&self` on a number, `bool` or `char` is passed as the value.
        let scalar = strip_borrow(&receiver_ty);
        let as_value = function.is_some_and(|function| takes_self_by_value(scalar, function));
        if as_value && matches!(receiver_ty, Type::Borrow { .. }) {
            // `receiver_ty` is a single borrow, whatever the source type is.
            let address = Box::new(self.lower_operand(receiver));
            let value = Operand::Copy(Place::Deref { address, ty: scalar.clone() });
            let value = if effects { self.freeze(value, scalar) } else { value };
            let scalar = scalar.clone();
            return std::iter::once((value, scalar)).chain(self.lower_arguments(args, borrow_args)).collect();
        }
        let borrows = matches!(self_param, Some(Ty::Borrow { .. })) && !matches!(receiver_ty, Type::Borrow { .. });
        let by_ref = borrows && !as_value;
        if by_ref
            && matches!(self_param, Some(Ty::Borrow { mutable: false, .. }))
            && let Some(literal) = self.lower_string_const(receiver)
        {
            let borrow = self.borrow_static(literal);
            return std::iter::once(borrow).chain(self.lower_arguments(args, borrow_args)).collect();
        }
        if borrows {
            self.check_receiver_alignment(receiver);
        }
        if effects && by_ref && matches!(self_param, Some(Ty::Borrow { mutable: true, .. })) {
            self.evaluate_place_operands(receiver, true);
            let args = self.lower_arguments(args, borrow_args);
            let receiver = self.lower_receiver(receiver);
            return std::iter::once((receiver, receiver_ty)).chain(args).collect();
        }
        if effects && by_ref {
            self.evaluate_place_operands(receiver, true);
        }
        let mut operand = if by_ref { self.lower_receiver(receiver) } else { self.lower_operand(receiver) };
        if effects && !by_ref {
            operand = self.freeze(operand, &receiver_ty);
        }
        std::iter::once((operand, receiver_ty)).chain(self.lower_arguments(args, borrow_args)).collect()
    }

    fn lower_operand(&mut self, expr: &Expr) -> Operand {
        let typed = self.typed;
        if let Some(coercion) = typed.coercion(expr)
            && self.uncoerced != expr.node()
        {
            return self.lower_dyn_coercion(expr, coercion);
        }
        self.at(expr_span(expr), |this| this.lower_operand_at(expr))
    }

    fn lower_operand_at(&mut self, expr: &Expr) -> Operand {
        if let Some(local) = self.evaluated.remove(expr) {
            let place = Place::Local(local);
            return if self.is_copy(&self.type_of(expr)) { Operand::Copy(place) } else { Operand::Move(place) };
        }
        if let Some(place) = self.evaluated_places.get(expr) {
            let place = place.clone();
            return if self.is_copy(&self.type_of(expr)) { Operand::Copy(place) } else { Operand::Move(place) };
        }
        if self.opens_box(expr) {
            let place = self.lower_opened(expr);
            return if self.is_copy(&self.type_of(expr)) { Operand::Copy(place) } else { Operand::Move(place) };
        }
        match expr {
            Expr::Literal(literal, _) => Operand::Constant(lower_literal(literal, &self.type_of(expr))),
            Expr::Ident(name, _) => self.lower_ident(name, expr),
            Expr::Comptime { expr: inner, .. } => self.lower_comptime(expr, inner),
            Expr::Quote(body, _) => {
                let splices =
                    splice_sites(body).into_iter().map(|(span, inner)| (span, self.lower_operand(inner))).collect();
                let code = self.declare_local(None, Type::Code, false);
                self.push(Statement::Assign(
                    Place::Local(code),
                    Rvalue::Quote { template: QuoteTemplate(body.clone()), splices },
                ));
                Operand::Move(Place::Local(code))
            }
            Expr::Call { .. } => self.lower_call(expr),
            Expr::Binary { left, right, .. } if self.type_of(expr) == Type::Never => {
                self.lower_operand(left);
                self.lower_operand(right);
                Operand::Constant(Constant::Unit)
            }
            Expr::Spawn { expr: operand, .. } => self.lower_spawn(operand),
            Expr::Closure { params, body, is_move, .. } => self.lower_closure(expr, params, body, *is_move),
            Expr::Yield(value, _) => self.lower_yield(value),
            Expr::Block(block) | Expr::Unsafe(block, _) => self.lower_block(block),
            Expr::If { condition, then_branch, else_branch, .. } => {
                let ty = self.type_of(expr);
                self.lower_if(condition, then_branch, else_branch.as_deref(), ty)
            }
            Expr::While { condition, body, .. } => {
                self.lower_while(condition, body);
                Operand::Constant(Constant::Unit)
            }
            Expr::Loop { body, .. } => {
                let ty = self.type_of(expr);
                self.lower_loop(body, &ty)
            }
            Expr::Match { scrutinee, arms, .. } => {
                let ty = self.type_of(expr);
                self.lower_match(scrutinee, arms, ty)
            }
            Expr::Select { arms, default, .. } => {
                let ty = self.type_of(expr);
                self.lower_select(arms, default.as_ref(), ty)
            }
            Expr::Return(value, _) => {
                let operand = match value.as_deref() {
                    Some(value) => {
                        let operand = self.lower_operand(value);
                        let ty = self.type_of(value);
                        self.detach(operand, ty)
                    }
                    None => Operand::Constant(Constant::Unit),
                };
                self.drop_scopes_from(1, &operand);
                self.terminate_and_abandon(Terminator::Return(operand));
                Operand::Constant(Constant::Unit)
            }
            Expr::Break(value, _) => self.lower_break(value.as_deref()),
            Expr::Continue(_) => {
                let loop_targets = self.loops.last().expect("continue outside a loop is rejected before lowering");
                self.leave_loop_body(loop_targets.continue_target, loop_targets.scope_depth)
            }
            Expr::AssociatedCall { ty, function, args, .. } => self.lower_associated_call(ty, function, args, expr),
            Expr::MethodCall { receiver, method, args, .. } => self.lower_method_call(receiver, method, args, expr),
            Expr::Try { expr: operand, .. } => self.lower_try(expr, operand),
            Expr::Assign { target, value, op, .. } => self.lower_assign_expr(target, value, op.is_some()),
            Expr::StructLiteral { ty, fields, .. } => self.lower_struct_literal(ty, fields, expr),
            _ => {
                let ty = self.type_of(expr);
                let place = self.lower_place(expr);
                if ty == Type::Unit && matches!(place, Place::Deref { .. }) {
                    return Operand::Constant(Constant::Unit);
                }
                if matches!(place, Place::Index { .. }) && self.is_copy(&ty) {
                    let temp = self.declare_local(None, ty, false);
                    self.push(Statement::Assign(Place::Local(temp), Rvalue::Use(Operand::Copy(place))));
                    Operand::Copy(Place::Local(temp))
                } else if self.is_copy(&ty) {
                    Operand::Copy(place)
                } else {
                    Operand::Move(place)
                }
            }
        }
    }

    fn lower_break(&mut self, value: Option<&Expr>) -> Operand {
        let value = value.map(|value| {
            let operand = self.lower_operand(value);
            let ty = self.type_of(value);
            self.detach(operand, ty)
        });
        let result = self.loops.last().expect("break outside a loop is rejected before lowering").result;
        if let (Some(result), Some(value)) = (result, value) {
            self.push(Statement::Assign(Place::Local(result), Rvalue::Use(value)));
        }
        let loop_targets = self.loops.last().expect("checked just above");
        self.leave_loop_body(loop_targets.break_target, loop_targets.scope_depth)
    }

    /// Drops the scopes inside a loop, from `depth` in, and jumps to `target`.
    fn leave_loop_body(&mut self, target: BasicBlockId, depth: usize) -> Operand {
        self.drop_scopes_from(depth, &Operand::Constant(Constant::Unit));
        self.terminate_and_abandon(Terminator::Goto(target));
        Operand::Constant(Constant::Unit)
    }

    /// Whether `name` is a `self` read as the borrow `ty` while its local holds
    /// the value: a method that borrows a `Copy` receiver is passed a copy.
    fn is_borrow_of_copied_self(&self, name: &str, ty: &Type, held: &Type) -> bool {
        name == "self" && matches!(ty, Type::Borrow { ty, .. } if **ty == *held)
    }

    /// The local of a `self` the method takes by borrow, when `expr` names it.
    /// The checker gives such a `self` its referent's type; the local holds
    /// the borrow.
    fn borrowed_self(&self, expr: &Expr) -> Option<Captured> {
        let Expr::Ident(name, _) = expr else { return None };
        let local = self.try_resolve(expr).filter(|_| name == "self")?;
        (matches!(local.ty, Type::Borrow { .. }) && !matches!(self.type_of(expr), Type::Borrow { .. })).then_some(local)
    }

    /// An identifier: a local, a unit enum variant, a const generic, a type
    /// value, a C function's address or a `const`.
    fn lower_ident(&mut self, name: &str, expr: &Expr) -> Operand {
        match self.try_resolve(expr) {
            Some(local) => {
                let ty = self.type_of(expr);
                if self.is_borrow_of_copied_self(name, &ty, &local.ty) {
                    let temp = self.declare_local(None, ty, false);
                    let borrow = Rvalue::Ref { mutable: false, place: local.place };
                    self.push(Statement::Assign(Place::Local(temp), borrow));
                    return Operand::Copy(Place::Local(temp));
                }
                if self.borrowed_self(expr).is_some() && (self.is_copy(&ty) || self.registry.derives_copy(&ty)) {
                    return Operand::Copy(Place::Deref { address: Box::new(Operand::Copy(local.place)), ty });
                }
                if self.is_copy(&ty) { Operand::Copy(local.place) } else { Operand::Move(local.place) }
            }
            None if self.registry.find_enum_by_variant(name).is_some() => {
                self.lower_enum_variant_construction(name, &[], expr)
            }
            None => match self.lower_const_generic(name) {
                Some(operand) => operand,
                None => match self.type_of(expr) {
                    Type::TypeValue(ty) => Operand::Constant(Constant::Type(*ty)),
                    ty @ Type::Fn(_, _, Some(_), ..) => self.lower_c_fn_pointer_address(name, ty),
                    ty @ Type::Fn(..) if !self.registry.consts.contains_key(name) => self.lower_fn_item_value(name, ty),
                    _ => self.lower_const(name),
                },
            },
        }
    }

    fn lower_rvalue(&mut self, expr: &Expr) -> Rvalue {
        let typed = self.typed;
        if let Some(coercion) = typed.coercion(expr)
            && self.uncoerced != expr.node()
        {
            return Rvalue::Use(self.lower_dyn_coercion(expr, coercion));
        }
        if self.opens_box(expr) {
            return Rvalue::Use(self.lower_operand(expr));
        }
        self.at(expr_span(expr), |this| this.lower_rvalue_at(expr))
    }

    fn lower_rvalue_at(&mut self, expr: &Expr) -> Rvalue {
        if self.evaluated.contains_key(expr) {
            // `Sender::send` reads its value as an rvalue.
            return Rvalue::Use(self.lower_operand(expr));
        }
        match expr {
            Expr::Binary { op, left, right, .. } => self.lower_binary_rvalue(op, left, right, expr),
            Expr::Unary { op: AstUnOp::Deref, .. } => {
                let place = self.lower_place(expr);
                if self.is_copy(&self.type_of(expr)) {
                    Rvalue::Use(Operand::Copy(place))
                } else {
                    Rvalue::Use(Operand::Move(place))
                }
            }
            Expr::Unary { op: AstUnOp::Neg, expr: inner, .. }
                if matches!(self.type_of(inner), Type::Struct(..) | Type::Enum(..)) =>
            {
                Rvalue::Use(self.lower_method_call(inner, "neg", &[], expr))
            }
            Expr::Unary { op: AstUnOp::Neg, expr: inner, .. }
                if let (Expr::Literal(Literal::Int(value), _), Type::Int(width)) =
                    (inner.as_ref(), self.type_of(expr)) =>
            {
                Rvalue::Use(Operand::Constant(Constant::Int(width.wrap(-*value), width)))
            }
            Expr::Unary { op, expr, .. } => {
                let operand = self.lower_operand(expr);
                Rvalue::UnaryOp(lower_unary_op(*op), operand)
            }
            Expr::Cast { expr: source, .. } => {
                let operand = self.lower_operand(source);
                let operand = self.enum_as_int(operand, &self.type_of(source));
                let target = self.type_of(expr);
                Rvalue::Cast { operand, target }
            }
            // A source-level `&expr`/`&mut expr` — distinct from
            // `Rvalue::Ref` uses the lowerer synthesizes itself elsewhere
            // (e.g. FFI output-pointer args), this is the first place a
            // *written* borrow expression reaches MIR at all. Needed for
            // `fn index(&self, i: Idx) -> &Output` bodies, which must
            // return one.
            Expr::Borrow { mutable, expr: inner, .. } => {
                if let Some(view) = self.lower_subslice(inner) {
                    return view;
                }
                if !*mutable && let Some(literal) = self.lower_string_const(inner) {
                    let place = Place::Deref { address: Box::new(literal), ty: Type::String };
                    return Rvalue::Ref { mutable: false, place };
                }
                let place = self.lower_place(inner);
                match &place {
                    Place::Local(local)
                        if matches!(
                            (&self.locals[local.0 as usize].ty, self.type_of(expr)),
                            (Type::Borrow { ty: held, .. }, Type::Borrow { ty: wanted, .. }) if **held == *wanted
                        ) =>
                    {
                        Rvalue::Use(Operand::Copy(place))
                    }
                    _ => Rvalue::Ref { mutable: *mutable, place },
                }
            }
            Expr::Tuple(items, _) if items.is_empty() => Rvalue::Use(Operand::Constant(Constant::Unit)),
            Expr::Tuple(items, _) => {
                let ty = self.type_of(expr);
                let fields = self.lower_operand_values(items);
                Rvalue::Aggregate { ty, variant: None, fields }
            }
            Expr::Array(items, _) => {
                let ty = self.type_of(expr);
                let fields = self.lower_operand_values(items);
                Rvalue::Aggregate { ty, variant: None, fields }
            }
            Expr::ArrayRepeat { value, .. } => self.lower_repeat(value, self.type_of(expr)),
            Expr::Literal(_, _)
            | Expr::Ident(_, _)
            | Expr::Call { .. }
            | Expr::AssociatedCall { .. }
            | Expr::MethodCall { .. }
            | Expr::Block(_)
            | Expr::Unsafe(_, _)
            | Expr::If { .. }
            | Expr::While { .. }
            | Expr::Loop { .. }
            | Expr::Match { .. }
            | Expr::Return(_, _)
            | Expr::Break(_, _)
            | Expr::Continue(_)
            | Expr::Try { .. }
            | Expr::Assign { .. }
            | Expr::Spawn { .. }
            | Expr::Closure { .. }
            | Expr::Select { .. }
            | Expr::Yield(_, _)
            | Expr::Field { .. }
            | Expr::Index { .. }
            | Expr::Comptime { .. }
            | Expr::Quote(..)
            | Expr::StructLiteral { .. } => Rvalue::Use(self.lower_operand(expr)),
            _ => panic!("this expression kind is not lowered yet: {expr:?}"),
        }
    }

    /// `left op right`: short-circuit `&&`/`||`, an ordering of structs and
    /// enums through `cmp`, an operator method, or a primitive operation.
    fn lower_binary_rvalue(&mut self, op: &BinaryOp, left: &Expr, right: &Expr, expr: &Expr) -> Rvalue {
        if matches!(op, BinaryOp::And | BinaryOp::Or) {
            return Rvalue::Use(self.lower_short_circuit(*op == BinaryOp::And, left, right));
        }
        if matches!(op, BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge)
            && has_operator_methods(strip_borrow(&self.type_of(left)))
        {
            let by_ref = self.method_takes_ref_operand(left, "cmp", right, expr);
            let order = self.lower_method_call_with(
                left,
                "cmp",
                std::slice::from_ref(right),
                expr,
                by_ref,
                Some(Type::Int(IntWidth::I64)),
            );
            return Rvalue::BinaryOp(lower_binary_op(*op), order, Operand::Constant(Constant::Int(0, IntWidth::I64)));
        }
        if matches!(op, BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge)
            && matches!(strip_borrow(&self.type_of(left)), Type::Tuple(_))
        {
            let order = self.lower_native_cmp(left, right);
            return Rvalue::BinaryOp(lower_binary_op(*op), order, Operand::Constant(Constant::Int(0, IntWidth::I64)));
        }
        if matches!(op, BinaryOp::Eq | BinaryOp::Ne) && has_operator_methods(strip_borrow(&self.type_of(left))) {
            return Rvalue::Use(self.lower_eq_method(*op == BinaryOp::Ne, left, right, expr));
        }
        if matches!(op, BinaryOp::Eq | BinaryOp::Ne) && matches!(strip_borrow(&self.type_of(left)), Type::Tuple(_)) {
            return Rvalue::Use(self.lower_native_eq(*op == BinaryOp::Ne, left, right));
        }
        if let Some(method) = binary_operator_method_name(*op)
            && type_name_of(&self.type_of(left)).is_some()
        {
            let by_ref = self.method_takes_ref_operand(left, method, right, expr);
            return Rvalue::Use(self.lower_method_call_with(
                left,
                method,
                std::slice::from_ref(right),
                expr,
                by_ref,
                None,
            ));
        }
        let (left, left_ty) = self.lower_compared(left);
        // A left operand that does not copy is a string, which the operator
        // borrows: the borrow checker keeps the right one from changing it.
        let left = if has_effects(right) && self.is_copy(&left_ty) { self.freeze(left, &left_ty) } else { left };
        let (right, _) = self.lower_compared(right);
        Rvalue::BinaryOp(lower_binary_op(*op), left, right)
    }

    /// An operand of a built-in binary operator, read through its borrows:
    /// `==` on two borrows of a primitive compares the values.
    fn lower_compared(&mut self, expr: &Expr) -> (Operand, Type) {
        let ty = self.type_of(expr);
        let operand = self.lower_operand(expr);
        if !matches!(ty, Type::Borrow { .. }) {
            return (operand, ty);
        }
        let borrow = self.declare_local(None, ty.clone(), false);
        self.push(Statement::Assign(Place::Local(borrow), Rvalue::Use(operand)));
        let (place, ty, _) = follow_borrows(Place::Local(borrow), ty, None);
        (Operand::Copy(place), ty)
    }

    /// `left == right` on a struct or enum is `left.eq(right)`, and
    /// `left != right` its negation; the right operand is borrowed when
    /// `eq` takes `&Self`, as for any overloaded operator.
    fn lower_eq_method(&mut self, ne: bool, left: &Expr, right: &Expr, call_expr: &Expr) -> Operand {
        let by_ref = self.method_takes_ref_operand(left, "eq", right, call_expr);
        let equal =
            self.lower_method_call_with(left, "eq", std::slice::from_ref(right), call_expr, by_ref, Some(Type::Bool));
        if !ne {
            return equal;
        }
        let differ = self.declare_local(None, Type::Bool, false);
        self.push(Statement::Assign(Place::Local(differ), Rvalue::UnaryOp(UnOp::Not, equal)));
        Operand::Copy(Place::Local(differ))
    }

    fn lower_associated_call(&mut self, ty: &Ty, function: &str, args: &[Expr], call_expr: &Expr) -> Operand {
        let typed = self.typed;
        if let Some(path) = typed.const_path(call_expr) {
            return self.lower_const_path(path, call_expr);
        }
        if let Some(call) = typed.trait_call(call_expr) {
            if call.receiver_is_argument {
                let (receiver, args) = args.split_first().expect("the type checker requires the receiver");
                return self.lower_method_call_with(receiver, function, args, call_expr, false, None);
            }
            return self.lower_trait_function(ty, call, args, call_expr);
        }
        let type_name = associated_call_type_name(ty);
        if self.registry.variant_index(&type_name, function).is_none() {
            return self.lower_plain_associated_call(&type_name, function, args, call_expr);
        }
        self.lower_enum_variant_construction(function, args, call_expr)
    }

    fn lower_plain_associated_call(
        &mut self,
        type_name: &str,
        function: &str,
        args: &[Expr],
        call_expr: &Expr,
    ) -> Operand {
        let ty = self.type_of(call_expr);
        if type_name == paco_types::BOX && function == "new" && self.registry.struct_field_order(type_name).is_none() {
            let call_args = self.lower_operand_values(args);
            return self.emit_call(CallTarget(BOX_NEW.to_string()), call_args, ty);
        }
        if function == "new" && self.is_cell_type(type_name) {
            let call_args = self.lower_operand_values(args);
            return self.cell_call("new", call_args, ty);
        }
        let type_name = primitive_owner(type_name);
        let qualified = format!("{type_name}::{function}");
        if self.registry.function(&qualified).is_some_and(is_builtin_grad) {
            return self.lower_grad(args, call_expr);
        }
        if self.registry.function(&qualified).is_some_and(is_builtin_test_assert) {
            return self.lower_test_assert(function, args, call_expr);
        }
        let base_target = self.registry.symbol(&qualified);
        let target = match self.typed.call_target(call_expr) {
            Some(target) => self.symbolic(target),
            None => self.symbolic_type_of(call_expr),
        };
        let (owner, callee, symbolic) = match self.registry.function(&qualified) {
            Some(callee) => (&[][..], Some(callee), self.own_generic_args(call_expr)),
            None if let Some(callee) = self.inner_dimension_callee(&target, function, &base_target) => {
                let mut symbolic = callee.args;
                symbolic.extend(self.own_generic_args(call_expr));
                (callee.owner, callee.function, symbolic)
            }
            None => {
                // `char::from_u32` gives an `Option<char>`, whose argument isn't one of `char`.
                let mut symbolic = if self.registry.owner_generics(type_name).is_empty() {
                    Vec::new()
                } else {
                    nominal_type_args(&target).to_vec()
                };
                symbolic.extend(self.own_generic_args(call_expr));
                let callee = self.registry.find_method_decl(type_name, function).map(|(decl, _)| decl);
                (self.registry.owner_generics(type_name), callee, symbolic)
            }
        };
        let (key, slots) = self.instance_of(owner, callee, &symbolic);
        let target = CallTarget(self.instantiations.record(&base_target, &key));
        let lowered = self.lower_operands(args);
        let mut call_args = self.hidden_values(owner, callee, &slots, &symbolic, &lowered);
        call_args.extend(lowered.into_iter().map(|(operand, _)| operand));
        self.emit_call(target, call_args, ty)
    }

    fn lower_enum_variant_construction(&mut self, function: &str, args: &[Expr], call_expr: &Expr) -> Operand {
        let result_ty = self.type_of(call_expr);
        let fields = self.lower_operand_values(args);
        let rvalue = Rvalue::Aggregate { ty: result_ty.clone(), variant: Some(function.to_string()), fields };
        let temp = self.declare_local(None, result_ty.clone(), false);
        self.push(Statement::Assign(Place::Local(temp), rvalue));
        if self.is_copy(&result_ty) { Operand::Copy(Place::Local(temp)) } else { Operand::Move(Place::Local(temp)) }
    }

    /// `Name { field: value }` of the union `ty`, whose other bytes are zero.
    fn lower_union_literal(&mut self, field: &str, value: &Expr, ty: Type) -> Operand {
        let value = self.lower_operand(value);
        let union = self.declare_local(None, ty.clone(), false);
        let zeros = Rvalue::Aggregate { ty, variant: None, fields: Vec::new() };
        self.push(Statement::Assign(Place::Local(union), zeros));
        let field = Place::Field { base: Box::new(Place::Local(union)), field: field.to_string() };
        self.push(Statement::Assign(field, Rvalue::Use(value)));
        Operand::Move(Place::Local(union))
    }

    fn lower_struct_literal(&mut self, ty: &Ty, fields: &[(String, Expr)], literal_expr: &Expr) -> Operand {
        let type_name = associated_call_type_name(ty);
        let result_ty = self.type_of(literal_expr);
        let variant = match (&result_ty, ty) {
            (Type::Enum(..), Ty::Path(path, _) | Ty::Generic { path, .. }) => path.last().cloned(),
            _ => None,
        };
        let order = match (&result_ty, &variant) {
            (Type::Enum(enum_name, _), Some(variant)) => self.registry.variant_field_order(enum_name, variant),
            _ => self.registry.struct_field_order(&type_name).unwrap_or_else(|| panic!("unknown struct `{type_name}`")),
        };

        if let ([(field, value)], Type::Struct(name, _)) = (fields, &result_ty)
            && self.layouts.is_union(name)
        {
            return self.lower_union_literal(field, value, result_ty.clone());
        }
        let operands = self.lower_operand_values(fields.iter().map(|(_, value)| value));
        let mut values: HashMap<&str, Operand> =
            fields.iter().map(|(field_name, _)| field_name.as_str()).zip(operands).collect();
        let ordered_operands: Vec<Operand> = order
            .iter()
            .map(|field_name| {
                values
                    .remove(field_name)
                    .unwrap_or_else(|| panic!("struct literal for `{type_name}` is missing field `{field_name}`"))
            })
            .collect();

        let rvalue = Rvalue::Aggregate { ty: result_ty.clone(), variant, fields: ordered_operands };
        let temp = self.declare_local(None, result_ty.clone(), false);
        self.push(Statement::Assign(Place::Local(temp), rvalue));
        if self.is_copy(&result_ty) { Operand::Copy(Place::Local(temp)) } else { Operand::Move(Place::Local(temp)) }
    }

    /// The address `base[index]` names: what `index` of the receiver's
    /// `Index` block returns, or `index_mut` of its `IndexMut` one when
    /// `expr` is assigned to.
    fn lower_index_dispatch_address(&mut self, expr: &Expr, base: &Expr, index: &[Expr]) -> Operand {
        let receiver_operand = self.lower_operand(base);
        let index_operand = match index {
            [single] => self.lower_operand(single),
            many => {
                let ty = Type::Tuple(many.iter().map(|item| self.type_of(item)).collect());
                let fields = self.lower_operand_values(many);
                let tuple = self.declare_local(None, ty.clone(), false);
                self.push(Statement::Assign(Place::Local(tuple), Rvalue::Aggregate { ty, variant: None, fields }));
                Operand::Move(Place::Local(tuple))
            }
        };
        let receiver_ty = self.symbolic_type_of(base);
        let type_name = type_name_of(&receiver_ty).unwrap_or_else(|| {
            panic!("indexing receiver has no resolvable named type and no built-in `[]T` layout: {receiver_ty:?}")
        });
        let call = self.typed.trait_call(expr);
        let method = call.map_or("index", |call| &call.method);
        let callee = self.callee(&receiver_ty, &type_name, method, call);
        // A view is the element's pointer and length by value; any other
        // borrow is the address of the element itself.
        let borrow = Type::Borrow { mutable: method == "index_mut", ty: Box::new(self.type_of(expr)) };
        let ptr_ty = if crate::is_view(&borrow) { borrow } else { Type::Int(IntWidth::I64) };
        let ptr_local = self.declare_local(None, ptr_ty, false);
        let (target, slots) = self.instance(&callee, &callee.args);
        let mut args = self.hidden_values(callee.owner, callee.function, &slots, &callee.args, &[]);
        args.push(receiver_operand);
        args.push(index_operand);
        let resume = self.reserve_block();
        self.finish_current(Terminator::Call { target, args, destination: Some(Place::Local(ptr_local)), resume });
        self.switch_to(resume);
        Operand::Copy(Place::Local(ptr_local))
    }

    /// Whether `receiver.method(operand)` takes a `&Self` parameter that the
    /// operator form passes a value to.
    fn method_takes_ref_operand(&self, receiver: &Expr, method: &str, operand: &Expr, call_expr: &Expr) -> bool {
        let receiver_ty = self.symbolic_type_of(receiver);
        type_name_of(&receiver_ty)
            .and_then(|name| self.callee(&receiver_ty, &name, method, self.typed.trait_call(call_expr)).function)
            .and_then(|decl| decl.params.get(1))
            .is_some_and(|param| matches!(param.ty, Ty::Borrow { mutable: false, .. }))
            && !matches!(self.type_of(operand), Type::Borrow { .. })
    }

    fn lower_method_call(&mut self, receiver: &Expr, method: &str, args: &[Expr], call_expr: &Expr) -> Operand {
        self.through_shared(receiver, |this| this.lower_method_call_on(receiver, method, args, call_expr))
    }

    fn lower_method_call_on(&mut self, receiver: &Expr, method: &str, args: &[Expr], call_expr: &Expr) -> Operand {
        let receiver_ty = self.symbolic_type_of(receiver);
        if let Some(trait_name) = vtable::dyn_trait_of(&receiver_ty).map(str::to_string) {
            return self.lower_dyn_method_call(receiver, &trait_name, method, args, call_expr);
        }
        if let Some((owner, trait_name)) = paco_types::dyn_owner(strip_borrow(&receiver_ty))
            && !(self.is_counted(owner) && matches!(method, "clone" | "strong_count"))
        {
            return self.lower_dyn_method_call(receiver, trait_name, method, args, call_expr);
        }
        let receiver_ty = self.type_of(receiver);
        if method == "clone" && matches!(strip_borrow(&receiver_ty), Type::Fn(..)) {
            let place = self.lower_place(receiver);
            let (place, ty) = self.function_place(place, receiver_ty);
            let clone = self.declare_local(None, ty, false);
            self.push(Statement::Assign(Place::Local(clone), Rvalue::Clone(place)));
            return Operand::Move(Place::Local(clone));
        }
        if method == "clone"
            && matches!(equality::strip_all_borrows(&receiver_ty), Type::Struct(name, _) if self.is_sender(name))
        {
            let place = self.lower_place_through_borrows(receiver);
            return self.clone_place(place, equality::strip_all_borrows(&receiver_ty));
        }
        self.lower_method_call_with(receiver, method, args, call_expr, false, None)
    }

    /// `offset`/`add` (element-scaled pointer arithmetic) and `is_null` on
    /// a `*const T`/`*mut T` receiver — composed from casts and ordinary
    /// arithmetic already lowered elsewhere, so neither backend needs a
    /// pointer-specific `Rvalue`. `read`/`write` reuse the same
    /// `Place::Deref` a source-level `*p`/`*p = v` already lowers to,
    /// which already copies any sized `pointee` (aggregates included) —
    /// each backend resolves the concrete size from its own
    /// `TypeLayouts` at codegen time.
    fn lower_pointer_method(
        &mut self,
        receiver: &Expr,
        pointee: &Type,
        method: &str,
        args: &[Expr],
        call_expr: &Expr,
    ) -> Operand {
        match method {
            "offset" | "add" => {
                let pointer = self.lower_operand(receiver);
                let index = self.lower_operand(&args[0]);
                let elem_size = self.layouts.size_of(pointee);
                let address = self.declare_local(None, Type::Int(IntWidth::I64), false);
                self.push(Statement::Assign(
                    Place::Local(address),
                    Rvalue::Cast { operand: pointer, target: Type::Int(IntWidth::I64) },
                ));
                let byte_offset = self.declare_local(None, Type::Int(IntWidth::I64), false);
                self.push(Statement::Assign(
                    Place::Local(byte_offset),
                    Rvalue::BinaryOp(
                        BinOp::Mul,
                        index,
                        Operand::Constant(Constant::Int(elem_size as i64, IntWidth::I64)),
                    ),
                ));
                let advanced = self.declare_local(None, Type::Int(IntWidth::I64), false);
                self.push(Statement::Assign(
                    Place::Local(advanced),
                    Rvalue::BinaryOp(
                        BinOp::WrappingAdd,
                        Operand::Copy(Place::Local(address)),
                        Operand::Copy(Place::Local(byte_offset)),
                    ),
                ));
                let ty = self.type_of(call_expr);
                let result = self.declare_local(None, ty.clone(), false);
                self.push(Statement::Assign(
                    Place::Local(result),
                    Rvalue::Cast { operand: Operand::Copy(Place::Local(advanced)), target: ty },
                ));
                Operand::Copy(Place::Local(result))
            }
            "is_null" => {
                let pointer = self.lower_operand(receiver);
                let address = self.declare_local(None, Type::Int(IntWidth::U64), false);
                self.push(Statement::Assign(
                    Place::Local(address),
                    Rvalue::Cast { operand: pointer, target: Type::Int(IntWidth::U64) },
                ));
                let result = self.declare_local(None, Type::Bool, false);
                self.push(Statement::Assign(
                    Place::Local(result),
                    Rvalue::BinaryOp(
                        BinOp::Eq,
                        Operand::Copy(Place::Local(address)),
                        Operand::Constant(Constant::Int(0, IntWidth::U64)),
                    ),
                ));
                Operand::Copy(Place::Local(result))
            }
            "read" => {
                let address = self.lower_operand(receiver);
                let place = Place::Deref { address: Box::new(address), ty: pointee.clone() };
                if self.is_copy(pointee) { Operand::Copy(place) } else { Operand::Move(place) }
            }
            "write" => {
                let address = self.lower_operand(receiver);
                let value = self.lower_operand(&args[0]);
                let place = Place::Deref { address: Box::new(address), ty: pointee.clone() };
                self.push(Statement::Assign(place, Rvalue::Use(value)));
                Operand::Constant(Constant::Unit)
            }
            _ => panic!("`{method}` on a raw pointer is not lowered yet"),
        }
    }

    /// `to_string` and `clone` on an integer, float, `bool` or `char` that
    /// no `methods` block declares; `None` for any other call. A primitive
    /// is `Copy`, so its `clone` (as `T: Clone` reaches it) is the value,
    /// read through the receiver's borrow when it has one.
    fn lower_primitive_method(&mut self, receiver: &Expr, receiver_ty: &Type, method: &str) -> Option<Operand> {
        let primitive = match method {
            "to_string" => receiver_ty,
            "clone" => strip_borrow(receiver_ty),
            _ => return None,
        };
        if !matches!(primitive, Type::Int(_) | Type::Float(_) | Type::Bool | Type::Char)
            || self.registry.find_method_decl(&primitive.name(), method).is_some()
        {
            return None;
        }
        let primitive = primitive.clone();
        let value = self.lower_operand(receiver);
        Some(match (method, receiver_ty) {
            ("to_string", _) => self.primitive_to_string(value, &primitive),
            (_, Type::Borrow { .. }) => Operand::Copy(Place::Deref { address: Box::new(value), ty: primitive }),
            _ => value,
        })
    }

    /// Whether `method` on a borrowed primitive is built into the compiler.
    fn is_primitive_intrinsic(&self, receiver_ty: &Type, method: &str) -> bool {
        let primitive = strip_borrow(receiver_ty);
        matches!(receiver_ty, Type::Borrow { .. })
            && self.registry.find_method_decl(&primitive.name(), method).is_none()
            && match primitive {
                Type::Int(_) => {
                    matches!(method, "to_string" | "clone") || paco_types::int_overflow_method(method).is_some()
                }
                Type::Float(_) => matches!(method, "to_string" | "clone") || MathOp::from_method(method).is_some(),
                Type::Bool | Type::Char => matches!(method, "to_string" | "clone"),
                _ => false,
            }
    }

    /// `borrow_args` passes each argument by shared reference, as an
    /// overloaded operator does for a `&Self` parameter; `result_ty`
    /// overrides the call expression's type when the operator's value is
    /// not the method's result.
    fn lower_method_call_with(
        &mut self,
        receiver: &Expr,
        method: &str,
        args: &[Expr],
        call_expr: &Expr,
        borrow_args: bool,
        result_ty: Option<Type>,
    ) -> Operand {
        if method == FOR_ITER_METHOD {
            // The same choice the type checker made: an iterator is its own cursor.
            let receiver_ty = self.type_of(receiver);
            let has = |method: &str| {
                type_name_of(&receiver_ty).is_some_and(|name| {
                    self.registry.find_method_decl(&name, method).is_some()
                        || self.has_block_method(&receiver_ty, method)
                })
            };
            let method = paco_types::for_iter_method(&receiver_ty);
            if has("next") || !has(method) {
                return self.lower_operand(receiver);
            }
            return self.lower_method_call_with(receiver, method, args, call_expr, borrow_args, result_ty);
        }
        let typed = self.typed;
        let trait_call = typed.trait_call(call_expr);
        if let Some(value) = trait_call.and_then(|call| self.lower_reference_clone(receiver, call)) {
            return value;
        }
        let mut receiver_ty = self.type_of(receiver);
        let block = trait_call.and_then(|call| self.traced_callee(&self.symbolic_type_of(receiver), call));
        if let Some(callee) = block {
            return self.lower_callee(callee, receiver, args, call_expr, borrow_args, result_ty);
        }
        if let Some(value) = self.lower_native_trait_method(receiver, &receiver_ty, method, args) {
            return value;
        }
        if self.is_primitive_intrinsic(&receiver_ty, method) {
            // These read their receiver's value, so a borrow is followed first.
            let value = self.lower_handle_receiver(receiver);
            receiver_ty = strip_borrow(&receiver_ty).clone();
            let temp = self.declare_local(None, receiver_ty.clone(), false);
            self.push(Statement::Assign(Place::Local(temp), Rvalue::Use(value)));
            self.evaluated.insert(receiver, temp);
        }
        if let Type::Float(_) = receiver_ty
            && let Some(op) = MathOp::from_method(method)
            && self.registry.find_method_decl(&receiver_ty.name(), method).is_none()
        {
            let operands = self.lower_operand_values(std::iter::once(receiver).chain(args));
            let result = self.declare_local(None, receiver_ty, false);
            self.push(Statement::Assign(Place::Local(result), Rvalue::Math(op, operands)));
            return Operand::Copy(Place::Local(result));
        }
        if args.is_empty()
            && let Some(value) = self.lower_primitive_method(receiver, &receiver_ty, method)
        {
            return value;
        }
        if let Type::Int(width) = receiver_ty
            && let Some((family, operation)) = paco_types::int_overflow_method(method)
        {
            let result_ty = self.type_of(call_expr);
            return self.lower_overflow_method(receiver, family, operation, args.first(), width, result_ty);
        }
        if method == "len"
            && let Some(len) = self.lower_len(receiver, &receiver_ty)
        {
            return len;
        }
        if matches!((method, strip_borrow(&receiver_ty)), ("as_ptr" | "as_mut_ptr", Type::Slice(_))) {
            return self.lower_slice_ptr_method(receiver, method, call_expr, result_ty);
        }
        if let Type::RawPointer { ty: pointee, .. } = strip_borrow(&receiver_ty) {
            let pointee = pointee.as_ref().clone();
            return self.lower_pointer_method(receiver, &pointee, method, args, call_expr);
        }
        let type_name = type_name_of(&receiver_ty)
            .or_else(|| match strip_borrow(&receiver_ty) {
                primitive @ (Type::Int(_) | Type::Float(_) | Type::Bool | Type::Char | Type::String) => {
                    Some(primitive.name())
                }
                _ => None,
            })
            .unwrap_or_else(|| panic!("method receiver has no resolvable named type: {receiver_ty:?}"));

        if self.is_cell_type(&type_name) || self.is_counted(&type_name) {
            return self.lower_cell_method(&type_name, method, receiver, args, call_expr);
        }

        if let ("Option" | "Result", "unwrap" | "expect") = (type_name.as_str(), method)
            && matches!(strip_borrow(&receiver_ty), Type::Enum(..))
        {
            return self.lower_unwrap(receiver, &type_name, method, args, call_expr);
        }
        match (type_name.as_str(), method) {
            ("Sender", "send") => return self.lower_channel_send(receiver, &args[0], call_expr),
            ("Sender", "close") => return self.lower_channel_close(receiver, "paco_rt_sender_close"),
            ("Receiver", "close") => return self.lower_channel_close(receiver, "paco_rt_receiver_close"),
            ("Receiver", "recv") => return self.lower_channel_recv(receiver, call_expr),
            ("Receiver", "next") => return self.lower_channel_next(receiver, call_expr),
            ("JoinHandle", "join") => return self.lower_join_handle_join(receiver, call_expr),
            ("Generator" | "LendingGenerator", "next") => return self.lower_generator_next(receiver, call_expr),
            ("TaskPanic", "message") => return self.lower_task_panic_message(receiver),
            ("TaskPanic", "is_cancelled") => return self.lower_task_panic_is_cancelled(receiver),
            _ => {}
        }

        if self.is_intrinsic(&type_name, method) {
            return self.lower_dim_intrinsic(receiver, method, args, call_expr);
        }
        let callee = self.callee(&self.symbolic_type_of(receiver), &type_name, method, trait_call);
        self.lower_callee(callee, receiver, args, call_expr, borrow_args, result_ty)
    }

    /// Lowers `slice.as_ptr()` / `slice.as_mut_ptr()` as a call to the
    /// `slice_as_ptr` / `slice_as_mut_ptr` intrinsic already handled by
    /// comptime, Cranelift, LLVM and autodiff.
    fn lower_slice_ptr_method(
        &mut self,
        receiver: &Expr,
        method: &str,
        call_expr: &Expr,
        result_ty: Option<Type>,
    ) -> Operand {
        self.single_borrow(receiver);
        let place = self.lower_place(receiver);
        let target = if method == "as_mut_ptr" { "slice_as_mut_ptr" } else { "slice_as_ptr" };
        let ty = result_ty.unwrap_or_else(|| self.type_of(call_expr));
        self.emit_call(CallTarget(target.to_string()), vec![Operand::Copy(place)], ty)
    }

    /// Inlined so a failed check reports the caller's location.
    fn lower_unwrap(
        &mut self,
        receiver: &Expr,
        type_name: &str,
        method: &str,
        args: &[Expr],
        call_expr: &Expr,
    ) -> Operand {
        let receiver_ty = self.type_of(receiver);
        let success = if type_name == "Option" { "Some" } else { "Ok" };
        let success_index = self.variant_tag(&receiver_ty, success);
        let receiver_operand = self.lower_operand(receiver);
        let scrutinee = self.declare_local(None, receiver_ty.clone(), false);
        self.push(Statement::Assign(Place::Local(scrutinee), Rvalue::Use(receiver_operand)));
        let discriminant = self.declare_local(None, Type::Int(IntWidth::I64), false);
        self.push(Statement::Assign(Place::Local(discriminant), Rvalue::Discriminant(Place::Local(scrutinee))));
        let success_block = self.reserve_block();
        let failure_block = self.reserve_block();
        self.finish_current(Terminator::SwitchInt {
            discriminant: Operand::Copy(Place::Local(discriminant)),
            targets: vec![(i128::from(success_index), success_block)],
            otherwise: failure_block,
        });

        self.switch_to(failure_block);
        let message = match (method, args) {
            ("expect", [message]) => self.lower_operand(message),
            _ if type_name == "Option" => {
                Operand::Constant(Constant::Str("called `Option::unwrap()` on a `None` value".to_string()))
            }
            _ => Operand::Constant(Constant::Str("called `Result::unwrap()` on an `Err` value".to_string())),
        };
        self.at(expr_span(call_expr), |this| this.lower_panic(message));

        self.switch_to(success_block);
        let value_ty = self.type_of(call_expr);
        let payload =
            Place::VariantField { base: Box::new(Place::Local(scrutinee)), variant: success.to_string(), index: 0 };
        let value = self.place_as_local_alias(payload, value_ty.clone());
        if self.is_copy(&value_ty) { Operand::Copy(Place::Local(value)) } else { Operand::Move(Place::Local(value)) }
    }

    fn emit_call(&mut self, target: CallTarget, call_args: Vec<Operand>, ty: Type) -> Operand {
        let destination = if matches!(ty, Type::Unit | Type::Never) {
            None
        } else {
            Some(Place::Local(self.declare_local(None, ty.clone(), false)))
        };
        let resume = self.reserve_block();
        self.finish_current(Terminator::Call { target, args: call_args, destination: destination.clone(), resume });
        self.switch_to(resume);
        if ty == Type::Never {
            self.terminate_and_abandon(Terminator::Unreachable);
        }
        match destination {
            Some(place) if self.is_copy(&ty) => Operand::Copy(place),
            Some(place) => Operand::Move(place),
            None => Operand::Constant(Constant::Unit),
        }
    }

    /// `operand?`: the payload of `Ok` or `Some`, or an early return with the
    /// `Err`, converted by `From` when the types differ, or with `None`.
    fn lower_try(&mut self, expr: &Expr, operand: &Expr) -> Operand {
        let operand_ty = self.type_of(operand);
        let Type::Enum(name, type_args) = &operand_ty else {
            panic!("`?` operand is not a Result or an Option: {operand_ty:?}");
        };
        let (kept, returned) = if name == "Option" { ("Some", "None") } else { ("Ok", "Err") };
        let kept_ty = type_args[0].clone();

        let scrutinee_place = self.lower_place(operand);
        let kept_index = self.variant_tag(&operand_ty, kept);

        let discriminant_temp = self.declare_local(None, Type::Int(IntWidth::I64), false);
        self.push(Statement::Assign(Place::Local(discriminant_temp), Rvalue::Discriminant(scrutinee_place.clone())));

        let kept_block = self.reserve_block();
        let return_block = self.reserve_block();
        self.finish_current(Terminator::SwitchInt {
            discriminant: Operand::Copy(Place::Local(discriminant_temp)),
            targets: vec![(i128::from(kept_index), kept_block)],
            otherwise: return_block,
        });

        self.switch_to(return_block);
        let fields = match type_args.get(1) {
            Some(src_err_ty) => vec![self.lower_try_error(expr, &scrutinee_place, src_err_ty.clone())],
            None => Vec::new(),
        };
        let expected_return = self.expected_return.clone();
        let early_result = self.declare_local(None, expected_return.clone(), false);
        self.push(Statement::Assign(
            Place::Local(early_result),
            Rvalue::Aggregate { ty: expected_return, variant: Some(returned.to_string()), fields },
        ));
        let early_result = Operand::Move(Place::Local(early_result));
        self.drop_scopes_from(1, &early_result);
        self.terminate_and_abandon(Terminator::Return(early_result));

        self.switch_to(kept_block);
        let payload = Place::VariantField { base: Box::new(scrutinee_place), variant: kept.to_string(), index: 0 };
        let local = self.place_as_local_alias(payload, kept_ty.clone());
        if self.is_copy(&kept_ty) { Operand::Copy(Place::Local(local)) } else { Operand::Move(Place::Local(local)) }
    }

    /// The error `?` returns: the operand's own, or what `From` makes of it.
    fn lower_try_error(&mut self, expr: &Expr, scrutinee: &Place, src_err_ty: Type) -> Operand {
        let payload = Place::VariantField { base: Box::new(scrutinee.clone()), variant: "Err".to_string(), index: 0 };
        let error = if self.is_copy(&src_err_ty) { Operand::Copy(payload) } else { Operand::Move(payload) };
        let Type::Enum(_, return_args) = &self.expected_return else {
            panic!("enclosing function's return type is not a Result: {:?}", self.expected_return);
        };
        let dst_err_ty = return_args[1].clone();
        if dst_err_ty == src_err_ty {
            return error;
        }
        let typed = self.typed;
        let call = typed.trait_call(expr).expect("the type checker found the conversion");
        let args: Vec<Type> = call.args.iter().map(|arg| self.symbolic(arg)).collect();
        let callee = self
            .trait_callee(&dst_err_ty, &call.trait_id, &args, &call.method)
            .unwrap_or_else(|| panic!("no `From` block converts {src_err_ty:?} to {dst_err_ty:?}"));
        let (target, slots) = self.instance(&callee, &callee.args);
        let lowered = [(error, src_err_ty)];
        let mut call_args = self.hidden_values(callee.owner, callee.function, &slots, &callee.args, &lowered);
        call_args.extend(lowered.into_iter().map(|(operand, _)| operand));
        self.emit_call(target, call_args, dst_err_ty)
    }
}

/// The local that `operand` is all of.
fn owned_local(operand: &Operand) -> Option<Local> {
    match operand {
        Operand::Move(Place::Local(local)) => Some(*local),
        _ => None,
    }
}

fn type_name_of(ty: &Type) -> Option<String> {
    match ty {
        Type::Struct(name, _) | Type::Enum(name, _) => Some(name.clone()),
        Type::Slice(_) => Some(paco_types::SLICE_TYPE_NAME.to_string()),
        Type::Array(_) => Some(paco_types::ARRAY_TYPE_NAME.to_string()),
        Type::Borrow { ty, .. } => type_name_of(ty),
        _ => None,
    }
}

/// Methods on a primitive type are global: the type has no owning module.
pub fn is_primitive_type_name(name: &str) -> bool {
    matches!(name, "string" | "char" | "bool" | "byte" | "float")
        || paco_types::FloatWidth::from_name(name).is_some()
        || matches!(name, "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64")
}

/// A nominal type's own concrete generic arguments (`Vec<i64>` -> `[i64]`),
/// empty for anything without any (including a non-generic nominal type,
/// which is exactly the case `InstantiationRegistry::record` treats as
/// "not generic, use the bare method name unchanged"). Strips a borrow
/// layer first, matching `type_name_of`'s own receiver-type handling.
fn nominal_type_args(ty: &Type) -> &[Type] {
    match ty {
        Type::Struct(_, args) | Type::Enum(_, args) | Type::Array(args) => args,
        Type::Slice(elem) => std::slice::from_ref(elem.as_ref()),
        Type::Borrow { ty, .. } | Type::RawPointer { ty, .. } => nominal_type_args(ty),
        _ => &[],
    }
}

/// Whether the operators of `ty` are its own `eq` and `cmp`.
fn has_operator_methods(ty: &Type) -> bool {
    matches!(ty, Type::Struct(..) | Type::Enum(..) | Type::Array(..))
}

/// `[]T`/`&[]T`/`&mut []T`, and `[T; N]`, all index the same way — the built-in case,
/// distinct from a structurally-dispatched user `index` method.
fn slice_elem_ty(ty: &Type) -> Option<Type> {
    match ty {
        Type::Slice(elem) => Some(elem.as_ref().clone()),
        Type::Array(args) => Some(args[0].clone()),
        Type::Borrow { ty, .. } => slice_elem_ty(ty),
        _ => None,
    }
}

fn associated_call_type_name(ty: &Ty) -> String {
    match ty {
        Ty::Path(path, _) => Some(path.join("::")),
        Ty::Generic { path, .. } => Some(path.join("::")),
        _ => None,
    }
    .unwrap_or_else(|| panic!("associated-call target must be a named type, got {ty:?}"))
}

/// The `IntWidth` an already-type-checked expression's `Constant::Int`
/// should carry; defaults to `I64` for non-integer expressions, where the
/// value is never read.
fn int_width_of(ty: &Type) -> IntWidth {
    match ty {
        Type::Int(width) => *width,
        _ => IntWidth::I64,
    }
}

/// Checks a widened `i128` arithmetic result against `width`'s own range
/// and narrows it back to `Constant::Int`'s `i64` bit-pattern payload.
/// Operands must already be widened through `IntWidth::to_i128`, not plain
/// `i64` arithmetic: a `u64` value past `i64::MAX` looks negative as `i64`,
/// so native `i64` checked arithmetic would misjudge its overflow.
fn checked_in_width(value: i128, width: IntWidth) -> Option<i64> {
    let (min, max) = width.range();
    (min..=max).contains(&value).then(|| width.from_i128(value))
}

/// A type whose whole value fits in a register.
fn is_scalar(ty: &Type) -> bool {
    matches!(ty, Type::Int(_) | Type::Float(_) | Type::Bool | Type::Char)
}

/// Whether `function` receives its `&self` of type `ty` as the value: a number,
/// `bool` or `char` is, unless the function changes it, or what it gives or
/// another parameter keeps may still point to it.
fn takes_self_by_value(ty: &Type, function: &FnDecl) -> bool {
    is_scalar(ty)
        && matches!(
            function.params.first().map(|param| &param.ty),
            Some(Ty::Borrow { mutable: false, lifetime: None, .. })
        )
        && function.return_ty.as_ref().is_none_or(holds_no_borrow)
        && function.params.iter().skip(1).all(|param| match &param.ty {
            Ty::Borrow { ty, .. } => holds_no_borrow(ty),
            ty => holds_no_borrow(ty),
        })
}

/// Whether no value of `ty`, as written, can hold a borrow. A name that isn't
/// known here, such as a struct's, may.
fn holds_no_borrow(ty: &Ty) -> bool {
    let known = |path: &[String]| matches!(path, [name] if name == "Self" || primitive_named(name).is_some());
    match ty {
        Ty::Path(path, _) => known(path),
        Ty::Generic { path, args, .. } => {
            matches!(path.as_slice(), [name] if matches!(name.as_str(), "Option" | "Result" | "Vec"))
                && args.iter().all(holds_no_borrow)
        }
        Ty::Tuple(items, _) => items.iter().all(holds_no_borrow),
        Ty::Never(_) => true,
        _ => false,
    }
}

fn strip_borrow(ty: &Type) -> &Type {
    match ty {
        Type::Borrow { ty, .. } => strip_borrow(ty),
        other => other,
    }
}

/// The value a `&pat` matches: what the borrow in `place` points to.
fn deref_place(place: &Place, ty: &Type) -> (Place, Type) {
    let Type::Borrow { ty: referent, .. } = ty else { panic!("reference pattern against a non-borrow value") };
    (Place::Deref { address: Box::new(Operand::Copy(place.clone())), ty: (**referent).clone() }, (**referent).clone())
}

/// The value at the end of the borrows `ty` starts with, and the borrow a
/// pattern looking inside it binds names through (see `bind_pattern_at`).
fn follow_borrows(mut place: Place, mut ty: Type, mut borrowed: Option<bool>) -> (Place, Type, Option<bool>) {
    while let Type::Borrow { mutable, ty: referent } = ty {
        place = Place::Deref { address: Box::new(Operand::Copy(place)), ty: (*referent).clone() };
        borrowed = Some(mutable && borrowed.unwrap_or(true));
        ty = *referent;
    }
    (place, ty, borrowed)
}

/// Whether the single-`SwitchInt` lowering in `lower_match` handles `pattern`.
fn is_switchable_pattern(pattern: &Pat) -> bool {
    match pattern {
        Pat::Literal(Literal::Int(_) | Literal::Bool(_), _) | Pat::Wildcard(_) | Pat::Ident(_, _) => true,
        Pat::Enum { fields, .. } => fields.iter().all(|field| matches!(field, Pat::Ident(_, _) | Pat::Wildcard(_))),
        _ => false,
    }
}

fn pattern_binds(pattern: &Pat) -> bool {
    match pattern {
        Pat::Ident(_, _) | Pat::Binding { .. } => true,
        Pat::Tuple(patterns, _) | Pat::Or(patterns, _) | Pat::Enum { fields: patterns, .. } => {
            patterns.iter().any(pattern_binds)
        }
        Pat::Struct { fields, .. } => fields.iter().any(|(_, pattern)| pattern_binds(pattern)),
        Pat::Reference { pattern, .. } => pattern_binds(pattern),
        Pat::Wildcard(_) | Pat::Literal(_, _) | Pat::Range { .. } | Pat::Splice(..) => false,
    }
}

fn lower_literal(literal: &Literal, ty: &Type) -> Constant {
    match literal {
        Literal::Int(value) => {
            let width = int_width_of(ty);
            Constant::Int(width.wrap(*value), width)
        }
        Literal::Float(value) => {
            let width = match ty {
                Type::Float(width) => *width,
                _ => FloatWidth::F64,
            };
            Constant::Float(width.round(*value).to_bits(), width)
        }
        Literal::Bool(value) => Constant::Bool(*value),
        Literal::String(value) => Constant::Str(value.clone()),
        Literal::Char(value) => Constant::Char(*value),
    }
}

/// `None` when the initializer needs more than literals, operators and
/// other constants (e.g. a `comptime` block), or when folding it would panic
/// (a zero divisor, an overflow): it is then lowered in place, and panics or
/// wraps as the same expression does anywhere else.
fn fold_const(
    expr: &Expr,
    consts: &HashMap<String, &Expr>,
    typed: &TypedModule<'_>,
    query: &dyn Fn(&Expr) -> Option<Constant>,
) -> Option<Constant> {
    let fold = |expr: &Expr| fold_const(expr, consts, typed, query);
    Some(match expr {
        Expr::Literal(literal, _) => {
            let ty = typed.type_of(expr).cloned().unwrap_or(Type::Int(IntWidth::I64));
            lower_literal(literal, &ty)
        }
        Expr::Ident(name, _) => fold(consts.get(name.as_str())?)?,
        Expr::AssociatedCall { .. } => match typed.const_path(expr)? {
            ConstPath::Own(name) => fold(consts.get(name.as_str())?)?,
            ConstPath::Imported(_) => return None,
        },
        Expr::Unary { op, expr, .. } => fold_unary(*op, fold(expr)?)?,
        Expr::Binary { op, left, right, .. } => fold_binary(*op, fold(left)?, fold(right)?)?,
        Expr::Call { .. } => query(expr)?,
        _ => return None,
    })
}

fn fold_unary(op: AstUnOp, operand: Constant) -> Option<Constant> {
    Some(match (op, operand) {
        (AstUnOp::Neg, Constant::Int(value, width)) => {
            Constant::Int(checked_in_width(width.to_i128(value).checked_neg()?, width)?, width)
        }
        (AstUnOp::Neg, Constant::Float(bits, width)) => Constant::Float((-f64::from_bits(bits)).to_bits(), width),
        (AstUnOp::Not, Constant::Bool(value)) => Constant::Bool(!value),
        (AstUnOp::BitNot, Constant::Int(value, width)) => Constant::Int(width.wrap(!width.to_i128(value)), width),
        (op, operand) => panic!("const initializer operator `{op:?}` not evaluable over {operand:?}"),
    })
}

fn fold_binary(op: BinaryOp, left: Constant, right: Constant) -> Option<Constant> {
    Some(match (op, left, right) {
        (BinaryOp::Add, Constant::Int(l, width), Constant::Int(r, _)) => {
            Constant::Int(checked_in_width(width.to_i128(l).checked_add(width.to_i128(r))?, width)?, width)
        }
        (BinaryOp::Sub, Constant::Int(l, width), Constant::Int(r, _)) => {
            Constant::Int(checked_in_width(width.to_i128(l).checked_sub(width.to_i128(r))?, width)?, width)
        }
        (BinaryOp::Mul, Constant::Int(l, width), Constant::Int(r, _)) => {
            Constant::Int(checked_in_width(width.to_i128(l).checked_mul(width.to_i128(r))?, width)?, width)
        }
        (BinaryOp::Div, Constant::Int(l, width), Constant::Int(r, _)) => {
            Constant::Int(checked_in_width(width.to_i128(l).checked_div(width.to_i128(r))?, width)?, width)
        }
        (BinaryOp::Rem, Constant::Int(l, width), Constant::Int(r, _)) => {
            Constant::Int(checked_in_width(width.to_i128(l).checked_rem(width.to_i128(r))?, width)?, width)
        }
        (BinaryOp::Eq, Constant::Int(l, _), Constant::Int(r, _)) => Constant::Bool(l == r),
        (BinaryOp::Ne, Constant::Int(l, _), Constant::Int(r, _)) => Constant::Bool(l != r),
        // Ordering goes through `to_i128` (same `u64`-past-`i64::MAX` reason
        // as the arithmetic arms above); a raw `i64 < i64` would misorder it.
        (BinaryOp::Lt, Constant::Int(l, width), Constant::Int(r, _)) => {
            Constant::Bool(width.to_i128(l) < width.to_i128(r))
        }
        (BinaryOp::Le, Constant::Int(l, width), Constant::Int(r, _)) => {
            Constant::Bool(width.to_i128(l) <= width.to_i128(r))
        }
        (BinaryOp::Gt, Constant::Int(l, width), Constant::Int(r, _)) => {
            Constant::Bool(width.to_i128(l) > width.to_i128(r))
        }
        (BinaryOp::Ge, Constant::Int(l, width), Constant::Int(r, _)) => {
            Constant::Bool(width.to_i128(l) >= width.to_i128(r))
        }
        (BinaryOp::BitAnd, Constant::Int(l, width), Constant::Int(r, _)) => {
            Constant::Int(width.wrap(width.to_i128(l) & width.to_i128(r)), width)
        }
        (BinaryOp::BitOr, Constant::Int(l, width), Constant::Int(r, _)) => {
            Constant::Int(width.wrap(width.to_i128(l) | width.to_i128(r)), width)
        }
        (BinaryOp::BitXor, Constant::Int(l, width), Constant::Int(r, _)) => {
            Constant::Int(width.wrap(width.to_i128(l) ^ width.to_i128(r)), width)
        }
        (op @ (BinaryOp::Shl | BinaryOp::Shr), Constant::Int(l, width), Constant::Int(r, amount_width)) => {
            let amount = amount_width.to_i128(r);
            if !(0..(width.bytes() * 8) as i128).contains(&amount) {
                return None;
            }
            let value = width.to_i128(l);
            let shifted = if op == BinaryOp::Shl { value << amount } else { value >> amount };
            Constant::Int(width.wrap(shifted), width)
        }
        (BinaryOp::Add, Constant::Float(l, width), Constant::Float(r, _)) => {
            Constant::Float(width.round(f64::from_bits(l) + f64::from_bits(r)).to_bits(), width)
        }
        (BinaryOp::Sub, Constant::Float(l, width), Constant::Float(r, _)) => {
            Constant::Float(width.round(f64::from_bits(l) - f64::from_bits(r)).to_bits(), width)
        }
        (BinaryOp::Mul, Constant::Float(l, width), Constant::Float(r, _)) => {
            Constant::Float(width.round(f64::from_bits(l) * f64::from_bits(r)).to_bits(), width)
        }
        (BinaryOp::Div, Constant::Float(l, width), Constant::Float(r, _)) => {
            Constant::Float(width.round(f64::from_bits(l) / f64::from_bits(r)).to_bits(), width)
        }
        (BinaryOp::Rem, Constant::Float(l, width), Constant::Float(r, _)) => {
            Constant::Float(width.round(f64::from_bits(l) % f64::from_bits(r)).to_bits(), width)
        }
        (BinaryOp::Add, Constant::Str(l), Constant::Str(r)) => Constant::Str(l + &r),
        (BinaryOp::And, Constant::Bool(l), Constant::Bool(r)) => Constant::Bool(l && r),
        (BinaryOp::Or, Constant::Bool(l), Constant::Bool(r)) => Constant::Bool(l || r),
        (BinaryOp::Eq, Constant::Bool(l), Constant::Bool(r)) => Constant::Bool(l == r),
        (BinaryOp::Ne, Constant::Bool(l), Constant::Bool(r)) => Constant::Bool(l != r),
        (op, left, right) => {
            panic!("const initializer operator `{op:?}` not evaluable over {left:?}, {right:?}")
        }
    })
}

fn binary_operator_method_name(op: BinaryOp) -> Option<&'static str> {
    match op {
        BinaryOp::Add => Some("add"),
        BinaryOp::Sub => Some("sub"),
        BinaryOp::Mul => Some("mul"),
        BinaryOp::Div => Some("div"),
        BinaryOp::Rem => Some("rem"),
        _ => None,
    }
}

fn lower_binary_op(op: BinaryOp) -> BinOp {
    match op {
        BinaryOp::Add => BinOp::Add,
        BinaryOp::Sub => BinOp::Sub,
        BinaryOp::Mul => BinOp::Mul,
        BinaryOp::Div => BinOp::Div,
        BinaryOp::Rem => BinOp::Rem,
        BinaryOp::Eq => BinOp::Eq,
        BinaryOp::Ne => BinOp::Ne,
        BinaryOp::Lt => BinOp::Lt,
        BinaryOp::Le => BinOp::Le,
        BinaryOp::Gt => BinOp::Gt,
        BinaryOp::Ge => BinOp::Ge,
        BinaryOp::And => BinOp::And,
        BinaryOp::Or => BinOp::Or,
        BinaryOp::BitAnd => BinOp::BitAnd,
        BinaryOp::BitOr => BinOp::BitOr,
        BinaryOp::BitXor => BinOp::BitXor,
        BinaryOp::Shl => BinOp::Shl,
        BinaryOp::Shr => BinOp::Shr,
    }
}

fn lower_unary_op(op: AstUnOp) -> UnOp {
    match op {
        AstUnOp::Not => UnOp::Not,
        AstUnOp::Neg => UnOp::Neg,
        AstUnOp::BitNot => UnOp::BitNot,
        AstUnOp::Deref => unreachable!("Deref is lowered directly in lower_rvalue"),
    }
}

/// Lowers `function`. Returns its own `Body` plus any top-level bodies
/// outlined while lowering it (`spawn`/`iter fn` thunks — task 4/6); the
/// caller must declare and define both, the same way it already declares
/// and defines every other top-level function.
pub fn lower_function(
    function: &FnDecl,
    typed: &TypedModule<'_>,
    registry: &TypeRegistry<'_>,
    drops: &DropPlan<'_>,
    layouts: &TypeLayouts<'_>,
    profile: Profile,
) -> (Body, Vec<(String, Body)>) {
    lower_function_with_substitutions(
        function,
        typed,
        registry,
        drops,
        layouts,
        profile,
        &HashMap::new(),
        &InstantiationRegistry::new(),
    )
}

/// Each constant `module` declares, a type's by `Type::NAME`.
pub fn module_constants(module: &Module) -> impl Iterator<Item = (String, &ConstDecl)> {
    module.items.iter().flat_map(|item| {
        let (owner, consts) = match item {
            Item::Const(decl) => (None, std::slice::from_ref(decl)),
            Item::Struct(decl) => (Some(decl.name.clone()), decl.consts.as_slice()),
            Item::Enum(decl) => (Some(decl.name.clone()), decl.consts.as_slice()),
            Item::Methods(block) => (block_owner(&block.target), block.consts.as_slice()),
            _ => (None, &[][..]),
        };
        consts.iter().map(move |decl| match &owner {
            Some(owner) => (format!("{owner}::{}", decl.name), decl),
            None => (decl.name.clone(), decl),
        })
    })
}

/// The symbol of a constant's initializer, which only compile-time evaluation
/// runs. No function's symbol has a space.
pub fn const_symbol(prefix: &str, name: &str) -> String {
    if prefix.is_empty() { format!("const {name}") } else { format!("const {prefix}::{name}") }
}

/// The initializer of `decl` as a function without parameters.
#[allow(clippy::too_many_arguments)]
pub fn lower_const_body(
    decl: &ConstDecl,
    typed: &TypedModule<'_>,
    registry: &TypeRegistry<'_>,
    drops: &DropPlan<'_>,
    layouts: &TypeLayouts<'_>,
    profile: Profile,
    instantiations: &InstantiationRegistry,
    source_text: &HashMap<Span, String>,
) -> (Body, Vec<(String, Body)>) {
    let ty = typed.type_of_const(&decl.value).cloned().unwrap_or(Type::Unknown);
    let substitutions = HashMap::new();
    let mut lowerer =
        Lowerer::new(typed, registry, drops, ty.clone(), profile, &substitutions, instantiations, layouts, source_text);
    lowerer.in_comptime = true;
    lowerer.span = decl.span;
    let value = lowerer.lower_operand(&decl.value);
    lowerer.finish_current(Terminator::Return(value));
    lowerer.into_body(profile, 0, ty, decl.span)
}

/// Same as [`lower_function`], but every type read from `typed` (the
/// generic `TypedModule`'s own cached types — locals, params, return type)
/// is passed through `substitute_generics(ty, substitutions)` before it
/// reaches codegen-facing MIR, and any generic method call this body's own
/// lowering discovers is recorded into `instantiations` instead of being
/// lowered eagerly. `substitutions` empty and a fresh, never-drained
/// `instantiations` (as `lower_function` passes) is exactly the pre-
/// existing, non-generic behavior — `generic-function-codegen`'s own task
/// 1.2 requirement.
#[allow(clippy::too_many_arguments)]
pub fn lower_function_with_substitutions(
    function: &FnDecl,
    typed: &TypedModule<'_>,
    registry: &TypeRegistry<'_>,
    drops: &DropPlan<'_>,
    layouts: &TypeLayouts<'_>,
    profile: Profile,
    substitutions: &HashMap<String, Type>,
    instantiations: &InstantiationRegistry,
) -> (Body, Vec<(String, Body)>) {
    lower_instance(
        function,
        typed,
        registry,
        drops,
        layouts,
        profile,
        substitutions,
        &[],
        instantiations,
        &HashMap::new(),
    )
}

/// Lowers one instance of a generic function. `hidden` names, in order, the
/// dimension names `substitutions` mentions whose values arrive as leading
/// `i64` arguments. `source_text` is `paco-driver`'s own raw-source lookup
/// for a `stdlib::test` assertion call's argument sub-expressions (empty for
/// every caller besides `paco-driver` itself — see `Lowerer::source_text`).
#[allow(clippy::too_many_arguments)]
pub fn lower_instance(
    function: &FnDecl,
    typed: &TypedModule<'_>,
    registry: &TypeRegistry<'_>,
    drops: &DropPlan<'_>,
    layouts: &TypeLayouts<'_>,
    profile: Profile,
    substitutions: &HashMap<String, Type>,
    hidden: &[String],
    instantiations: &InstantiationRegistry,
    source_text: &HashMap<Span, String>,
) -> (Body, Vec<(String, Body)>) {
    let expected_return = typed.type_of_fn_return(function).cloned().unwrap_or(Type::Unknown);
    let named_return = paco_types::substitute_generics(&expected_return, substitutions);
    let expected_return = paco_types::erase_symbolic(&named_return);
    let mut lowerer = Lowerer::new(
        typed,
        registry,
        drops,
        expected_return,
        profile,
        substitutions,
        instantiations,
        layouts,
        source_text,
    );
    lowerer.in_comptime = is_comptime_only(function);
    if function.is_iter {
        lowerer.declare_local(Some("$generator".to_string()), address_ty(), false);
        lowerer.declare_local(Some("$item".to_string()), address_ty(), false);
    }
    let own_params = lowerer.locals.len();
    for name in hidden {
        let local = lowerer.declare_local(Some(paco_types::display_name(name)), Type::Int(IntWidth::I64), false);
        lowerer.atom_values.insert(name.clone(), Operand::Copy(Place::Local(local)));
    }

    let mut bound = Vec::new();
    let mut named_params = vec![Type::Int(IntWidth::I64); hidden.len()];
    for param in &function.params {
        let ty = typed.type_of_param(param).cloned().unwrap_or(Type::Unknown);
        if !hidden.is_empty() {
            let named = paco_types::substitute_generics(&ty, &typed.dim_params_in(&ty));
            named_params.push(paco_types::substitute_generics(&named, substitutions));
        }
        let ty = paco_types::erase_symbolic(&paco_types::substitute_generics(&ty, substitutions));
        let is_number_self = is_scalar(&ty) && matches!(&param.pattern, Pat::Ident(name, _) if name == "self");
        let ty = match &param.ty {
            Ty::Borrow { mutable, .. }
                if !registry.is_copy(&ty) || is_number_self && !takes_self_by_value(&ty, function) =>
            {
                Type::Borrow { mutable: *mutable, ty: Box::new(ty) }
            }
            _ => ty,
        };
        let name = match &param.pattern {
            Pat::Ident(name, _) => Some(name.clone()),
            _ => None,
        };
        let is_named = name.is_some() && !function.is_unread;
        let local = lowerer.declare_local(name, ty, false);
        if is_named {
            bound.push((lowerer.binding_id(&param.pattern), local));
        }
    }
    lowerer.span = function.span;
    for (id, local) in bound {
        lowerer.bind(id, local);
    }

    if function.is_unread {
        // Only what declares it is known.
        lowerer.finish_current(Terminator::Unreachable);
    } else {
        let result = lowerer.lower_block(&function.body);
        lowerer.span = function.body.span;
        lowerer.finish_current(Terminator::Return(result));
    }

    let return_ty = lowerer.expected_return.clone();
    let param_count = own_params + hidden.len() + function.params.len();
    if function.is_iter {
        let (body, mut outlined) = lowerer.into_body(profile, param_count, Type::Unit, function.span);
        return (split_generator(&function.name, body, return_ty, &mut outlined), outlined);
    }
    let (mut body, outlined) = lowerer.into_body(profile, param_count, return_ty, function.span);
    body.extern_c = function.extern_abi.is_some();
    if !hidden.is_empty() {
        body.signature =
            Some(Box::new(Signature { hidden: hidden.to_vec(), params: named_params, result: named_return }));
    }
    (body, outlined)
}

/// A `comptime fn`, or a function taking or returning a `type` or `Code`:
/// it only ever runs during compilation.
/// A type parameter left in `ty` once its instance's substitutions apply. A
/// dimension or const argument does not decide the layout, and a dimension
/// name (an atom or an existential) is symbolic, not unresolved.
fn unresolved_generic<'t>(ty: &'t Type, registry: &TypeRegistry<'_>) -> Option<&'t str> {
    match ty {
        Type::Generic(name) if !paco_types::is_atom(name) && !paco_types::is_existential(name) => Some(name),
        Type::Struct(name, items) | Type::Enum(name, items) => {
            let params: Vec<_> = registry.owner_generics(name).iter().filter(|param| param.takes_argument()).collect();
            items.iter().enumerate().find_map(|(index, item)| {
                params
                    .get(index)
                    .is_none_or(|param| param.kind == GenericParamKind::Type)
                    .then(|| unresolved_generic(item, registry))
                    .flatten()
            })
        }
        Type::Tuple(items) => items.iter().find_map(|item| unresolved_generic(item, registry)),
        Type::Array(args) => unresolved_generic(&args[0], registry),
        Type::Borrow { ty, .. } | Type::RawPointer { ty, .. } | Type::Slice(ty) => unresolved_generic(ty, registry),
        Type::Fn(params, ret, ..) => {
            params.iter().chain([ret.as_ref()]).find_map(|item| unresolved_generic(item, registry))
        }
        _ => None,
    }
}

/// The call `Box::new(value)` lowers to.
pub const BOX_NEW: &str = "$box::new";

/// Prefix of the call a `grad(f, inputs)` lowers to, followed by `f`'s symbol.
pub const GRAD_PREFIX: &str = "$grad:";

fn is_builtin_grad(function: &FnDecl) -> bool {
    function.attrs.iter().any(|attr| {
        attr.name == "builtin"
            && matches!(attr.args.first(), Some(paco_syntax::ast::AttributeArg::Path(path, _)) if path == &["grad"])
    })
}

/// `stdlib::test`'s nine `#[builtin(name)]`-tagged assertion functions
/// (`compiler/paco-types` and `compiler/paco-borrow` each keep their own
/// independent copy of this same check, per `#[builtin(grad)]`'s own
/// precedent — see `unit-testing`'s design.md).
const TEST_ASSERT_BUILTINS: &[&str] = &[
    "assert",
    "assert_eq",
    "assert_ne",
    "assert_true",
    "assert_false",
    "assert_some",
    "assert_none",
    "assert_ok",
    "assert_err",
];

fn is_builtin_test_assert(function: &FnDecl) -> bool {
    function.attrs.iter().any(|attr| {
        attr.name == "builtin"
            && matches!(attr.args.first(), Some(paco_syntax::ast::AttributeArg::Path(path, _)) if path.len() == 1 && TEST_ASSERT_BUILTINS.contains(&path[0].as_str()))
    })
}

pub fn is_comptime_only(function: &FnDecl) -> bool {
    let compile_time =
        |ty: &Ty| matches!(ty, Ty::Path(path, _) if path.as_slice() == ["type"] || path.as_slice() == ["Code"]);
    function.is_comptime
        || function.params.iter().any(|param| compile_time(&param.ty))
        || function.return_ty.as_ref().is_some_and(compile_time)
}

/// The address of a block or of an item, in the code of a generator.
fn address_ty() -> Type {
    Type::RawPointer { mutable: true, ty: Box::new(Type::Int(IntWidth::U8)) }
}

/// Splits the lowered `body` of the `iter fn` `name` in two (`crate::generator`):
/// the resume function that runs it, outlined, and the function that a call of
/// the `iter fn` runs, which moves its arguments into a new generator.
fn split_generator(name: &str, mut body: Body, ty: Type, outlined: &mut Vec<(String, Body)>) -> Body {
    let param_count = body.param_count - RESUME_PARAMS;
    let mut locals = body.locals[RESUME_PARAMS..body.param_count].to_vec();
    let (profile, span) = (body.profile, body.span);

    body.param_count = RESUME_PARAMS;
    body.generator_params = Some(param_count);
    body.return_ty = Type::Bool;
    for block in &mut body.blocks {
        if let Terminator::Return(finished) = &mut block.terminator {
            *finished = Operand::Constant(Constant::Bool(false));
        }
    }
    let resume = format!("{}_{name}", fresh_thunk_name("generator"));
    outlined.push((resume.clone(), body));

    let args = (0..param_count).map(|index| Operand::Move(Place::Local(Local(index as u32)))).collect();
    let made = Place::Local(Local(param_count as u32));
    locals.push(LocalDecl { name: None, ty: ty.clone(), mutable: false });
    Body {
        locals,
        blocks: vec![BasicBlock {
            statements: vec![Statement::Assign(made.clone(), Rvalue::Generator { resume, args })],
            terminator: Terminator::Return(Operand::Move(made)),
        }],
        profile,
        param_count,
        return_ty: ty,
        extern_c: false,
        generator_params: None,
        signature: None,
        span,
        spans: Vec::new(),
    }
}

/// The dimension a generic argument in a declaration's own fields stands for.
fn dimension_identity(arg: &Ty, generics: &[String]) -> Type {
    match arg {
        Ty::Const(expr, _) => match expr.as_ref() {
            Expr::Literal(Literal::Int(value), _) => {
                Type::Dim(paco_types::Dim::Const(paco_types::ConstExpr::lit(*value as i64)))
            }
            _ => Type::Dim(paco_types::Dim::Dyn),
        },
        Ty::Path(path, _) if path.len() == 1 && generics.contains(&path[0]) => Type::Generic(path[0].clone()),
        Ty::Expand(name, _) if generics.contains(name) => Type::Generic(name.clone()),
        _ => Type::Dim(paco_types::Dim::Dyn),
    }
}

/// The primitive type that a program writes as `name`.
fn primitive_named(name: &str) -> Option<Type> {
    Some(match name {
        "i8" => Type::Int(IntWidth::I8),
        "i16" => Type::Int(IntWidth::I16),
        "i32" => Type::Int(IntWidth::I32),
        "i64" => Type::Int(IntWidth::I64),
        "u8" | "byte" => Type::Int(IntWidth::U8),
        "u16" => Type::Int(IntWidth::U16),
        "u32" => Type::Int(IntWidth::U32),
        "u64" => Type::Int(IntWidth::U64),
        "char" => Type::Char,
        "bool" => Type::Bool,
        "string" => Type::String,
        name => Type::Float(paco_types::FloatWidth::from_name(name)?),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn instantiation_registry_records_the_same_pair_once() {
        let registry = InstantiationRegistry::new();
        let first = registry.record("Vec::push", &[Type::Int(IntWidth::I64)]);
        let second = registry.record("Vec::push", &[Type::Int(IntWidth::I64)]);
        assert_eq!(first, second);
        assert_eq!(registry.drain_pending().len(), 1);
        assert_eq!(registry.drain_pending().len(), 0);
    }

    #[test]
    fn instantiation_registry_is_a_no_op_for_non_generic_calls() {
        let registry = InstantiationRegistry::new();
        let name = registry.record("Vec::len", &[]);
        assert_eq!(name, "Vec::len");
        assert!(registry.drain_pending().is_empty());
    }

    #[test]
    #[should_panic(expected = "exceeded the instantiation cap")]
    fn instantiation_registry_panics_past_its_cap() {
        let registry = InstantiationRegistry::new().with_max_instantiations(2);
        registry.record("Vec::push", &[Type::Int(IntWidth::I8)]);
        registry.record("Vec::push", &[Type::Int(IntWidth::I16)]);
        registry.record("Vec::push", &[Type::Int(IntWidth::I32)]);
    }
}
