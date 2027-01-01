//! Which types may cross from one task into another (spec §3, "What may
//! cross into a task").

use std::collections::{HashMap, HashSet};

use paco_span::{NodeId, Span};
use paco_syntax::ast::{self, FieldDecl, Item, Module, Ty, VariantFields};

use crate::{Type, scalar_type, traits::substitute_once};

/// Why a type cannot cross into another task.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnsafeKind {
    /// `Rc`, `Cell` or `RefCell`.
    SharedCell,
    /// A Paco function value; an `extern "C"` one is a plain address.
    Function,
    Dyn,
    Generator,
    RawPointer,
}

/// The part of a type that keeps it out of other tasks. `member` is the field
/// or variant payload whose declaration names it, or `None` when the type
/// itself, or one of its generic arguments, does.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnsafePath {
    pub kind: UnsafeKind,
    pub member: Option<(String, Span)>,
}

/// What the declaration of a struct or enum says, whatever its type arguments:
/// those are checked where the type is written.
#[derive(Clone, Debug, Default)]
struct Decl {
    unsafe_member: Option<UnsafePath>,
    holds_borrow: bool,
    holds_fn: bool,
    /// It declares a `drop` method of its own.
    has_drop: bool,
    /// A field is a generator, whose drop runs those of the values its body
    /// has alive. Its type doesn't name them.
    holds_generator: bool,
    /// The declarations its fields name, by index.
    fields: Vec<usize>,
    params: Vec<String>,
    /// The type of each field, or of each part of a variant, over `params`.
    members: Vec<(String, Type)>,
}

/// The structs and enums a module can reach, private ones of its imports
/// included.
#[derive(Clone, Debug, Default)]
pub struct TaskTypes {
    decls: Vec<Decl>,
    /// Every spelling of a type in the module being checked.
    names: HashMap<String, usize>,
}

/// A call that fixes type parameters of `callee`.
#[derive(Clone, Debug)]
pub struct GenericCall {
    pub caller: String,
    pub callee: Callee,
    pub substitutions: Vec<(String, Type)>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum Callee {
    /// A function, or `Type::method`.
    Item(String),
    /// These methods of whatever type `on` turns out to be.
    Methods { on: Type, names: Vec<String> },
}

fn builtin_kind(name: &str) -> Option<UnsafeKind> {
    match name.strip_prefix("core::").unwrap_or(name) {
        "Rc" | "Cell" | "RefCell" => Some(UnsafeKind::SharedCell),
        "Generator" | "LendingGenerator" => Some(UnsafeKind::Generator),
        _ => None,
    }
}

/// Whether the built-in type `name` is a generator. It holds whatever its
/// `iter fn` was given, borrows included, and its type doesn't say what.
pub fn is_generator(name: &str) -> bool {
    builtin_kind(name) == Some(UnsafeKind::Generator)
}

/// Whether the type written `ty` has a raw pointer in it.
pub(crate) fn names_raw_pointer(ty: &Ty) -> bool {
    match ty {
        Ty::RawPointer { .. } => true,
        Ty::Borrow { ty, .. } | Ty::Slice(ty, _) => names_raw_pointer(ty),
        Ty::Array(args, _) => names_raw_pointer(&args[0]),
        Ty::Tuple(items, _) | Ty::Generic { args: items, .. } => items.iter().any(names_raw_pointer),
        _ => false,
    }
}

/// The names one module's source can write, resolved to declarations.
struct Scope<'a> {
    own: HashMap<&'a str, usize>,
    /// Each name a `use` binds, with the modules it may mean.
    uses: HashMap<&'a str, usize>,
}

struct Builder<'a> {
    scopes: Vec<Scope<'a>>,
    prelude: Option<usize>,
    /// The name of each declaration in the module being checked.
    spelled: Vec<String>,
    decls: Vec<Decl>,
}

impl<'a> Builder<'a> {
    fn resolve(&self, path: &[String], home: usize) -> Option<usize> {
        let (name, qualifier) = path.split_last()?;
        let in_prelude = || self.prelude.and_then(|prelude| self.scopes[prelude].own.get(name.as_str()).copied());
        match qualifier.last() {
            None => self.scopes[home].own.get(name.as_str()).copied().or_else(in_prelude),
            Some(module) => match self.scopes[home].uses.get(module.as_str()) {
                Some(module) => self.scopes[*module].own.get(name.as_str()).copied(),
                None if module == "core" => in_prelude(),
                None => None,
            },
        }
    }

    /// The type written `ty` in a declaration over `params`. What no borrow can
    /// be in, as a dimension, is `()`.
    fn resolved(&self, ty: &Ty, home: usize, params: &[String]) -> Type {
        let one = |ty: &Ty| self.resolved(ty, home, params);
        let all = |types: &[Ty]| types.iter().map(one).collect::<Vec<_>>();
        let named = |path: &[String], args: &[Ty]| {
            let name = self.resolve(path, home).map_or_else(|| path.join("::"), |index| self.spelled[index].clone());
            Type::Struct(name, all(args))
        };
        match ty {
            Ty::Path(path, _) if path.len() == 1 && params.contains(&path[0]) => Type::Generic(path[0].clone()),
            Ty::Path(path, _) => scalar_type(path).unwrap_or_else(|| named(path, &[])),
            Ty::Generic { path, args, .. } => named(path, args),
            Ty::Tuple(items, _) if items.is_empty() => Type::Unit,
            Ty::Tuple(items, _) => Type::Tuple(all(items)),
            Ty::Slice(item, _) => Type::Slice(Box::new(one(item))),
            Ty::Array(args, _) => Type::array(one(&args[0]), Type::Unit),
            Ty::Borrow { mutable, ty, .. } => Type::Borrow { mutable: *mutable, ty: Box::new(one(ty)) },
            Ty::RawPointer { mutable, ty, .. } => Type::RawPointer { mutable: *mutable, ty: Box::new(one(ty)) },
            Ty::Dyn { trait_path, .. } => Type::Dyn(trait_path.join("::")),
            Ty::Fn { params: takes, return_ty, extern_abi, is_unsafe, is_move, .. } => Type::Fn(
                all(takes),
                Box::new(return_ty.as_deref().map_or(Type::Unit, one)),
                extern_abi.clone(),
                *is_unsafe,
                *is_move,
            ),
            Ty::Const(..) | Ty::DynDim(_) | Ty::Expand(..) | Ty::Existential(..) => Type::Unit,
            _ => Type::Unknown,
        }
    }

    /// Adds what the member type `ty` brings to `decl`.
    fn read(&self, ty: &Ty, member: &(String, Span), home: usize, pointers_vouched: bool, decl: &mut Decl) {
        let mut found = |kind| {
            decl.unsafe_member.get_or_insert_with(|| UnsafePath { kind, member: Some(member.clone()) });
        };
        match ty {
            Ty::Path(path, _) | Ty::Generic { path, .. } => {
                match self.resolve(path, home) {
                    Some(index) => decl.fields.push(index),
                    None => {
                        if let Some(kind) = builtin_kind(&path.join("::")) {
                            found(kind);
                            if kind == UnsafeKind::Generator {
                                decl.holds_generator = true;
                                decl.holds_borrow = true;
                            }
                        }
                    }
                }
                // `Box<dyn Trait>` and `Arc<dyn Trait>` only hold a task-safe value.
                if let Ty::Generic { args, .. } = ty
                    && !matches!(args.as_slice(), [Ty::Dyn { .. }])
                {
                    for arg in args {
                        self.read(arg, member, home, pointers_vouched, decl);
                    }
                }
            }
            Ty::Tuple(items, _) => {
                for item in items {
                    self.read(item, member, home, pointers_vouched, decl);
                }
            }
            Ty::Slice(item, _) => self.read(item, member, home, pointers_vouched, decl),
            Ty::Array(args, _) => self.read(&args[0], member, home, pointers_vouched, decl),
            Ty::Borrow { ty, .. } => {
                decl.holds_borrow = true;
                self.read(ty, member, home, pointers_vouched, decl);
            }
            Ty::RawPointer { .. } if !pointers_vouched => found(UnsafeKind::RawPointer),
            Ty::Dyn { .. } => found(UnsafeKind::Dyn),
            Ty::Fn { extern_abi: None, is_move: false, .. } => {
                found(UnsafeKind::Function);
                decl.holds_fn = true;
            }
            _ => {}
        }
    }
}

fn read_fields(fields: &[FieldDecl]) -> Vec<(&Ty, (String, Span))> {
    fields.iter().map(|field| (&field.ty, (field.name.clone(), field.span))).collect()
}

impl TaskTypes {
    pub(crate) fn new(module: &Module, imports: &[(String, &Module)]) -> Self {
        let modules: Vec<&Module> = std::iter::once(module).chain(imports.iter().map(|(_, module)| *module)).collect();
        let mut declared = Vec::new();
        let mut scopes = Vec::new();
        for (home, module) in modules.iter().enumerate() {
            let mut own = HashMap::new();
            for item in &module.items {
                let name = match item {
                    Item::Struct(decl) => decl.name.as_str(),
                    Item::Enum(decl) => decl.name.as_str(),
                    _ => continue,
                };
                own.insert(name, declared.len());
                declared.push((home, name, item));
            }
            let mut uses = HashMap::new();
            if home == 0 {
                uses.extend(imports.iter().enumerate().map(|(index, (name, _))| (name.as_str(), index + 1)));
            }
            for item in &module.items {
                let Item::Use(decl) = item else { continue };
                let Some(last) = decl.path.last() else { continue };
                let target = imports.iter().position(|(name, imported)| {
                    name == last || imported.name.as_ref().is_some_and(|module| &module.name == last)
                });
                if let Some(target) = target {
                    uses.entry(decl.alias.as_ref().unwrap_or(last).as_str()).or_insert(target + 1);
                }
            }
            scopes.push(Scope { own, uses });
        }
        let prelude = imports.iter().position(|(name, _)| name.is_empty()).map(|index| index + 1);
        let spelled = declared.iter().map(|(home, name, _)| match home.checked_sub(1).map(|index| &imports[index].0) {
            Some(qualifier) if !qualifier.is_empty() => format!("{qualifier}::{name}"),
            _ => (*name).to_string(),
        });
        let mut builder = Builder { scopes, prelude, spelled: spelled.collect(), decls: Vec::new() };
        for (home, name, item) in &declared {
            let mut decl = Decl { has_drop: declares_drop(modules[*home], name, item), ..Decl::default() };
            let (generics, members, vouched) = match item {
                Item::Struct(item) => (&item.generics, read_fields(&item.fields), is_marked(&item.attrs)),
                Item::Enum(item) => {
                    let members = item.variants.iter().flat_map(|variant| match &variant.fields {
                        VariantFields::Unit => Vec::new(),
                        VariantFields::Tuple(types) => {
                            types.iter().map(|ty| (ty, (variant.name.clone(), variant.span))).collect()
                        }
                        VariantFields::Struct(fields) => read_fields(fields),
                    });
                    (&item.generics, members.collect(), false)
                }
                _ => continue,
            };
            decl.params = ast::generic_names(generics);
            for (ty, member) in members {
                builder.read(ty, &member, *home, vouched, &mut decl);
                let resolved = builder.resolved(ty, *home, &decl.params);
                decl.members.push((member.0, resolved));
            }
            builder.decls.push(decl);
        }
        // The spellings `Type` uses: a bare name of this module or the
        // prelude, `module::Name`, and a bare name an import's signature
        // brought along, which loses to every other meaning.
        let mut names: HashMap<String, usize> = HashMap::new();
        for (name, index) in &builder.scopes[0].own {
            names.insert(name.to_string(), *index);
        }
        for (position, (qualifier, _)) in imports.iter().enumerate() {
            for (name, index) in &builder.scopes[position + 1].own {
                let key = if qualifier.is_empty() { name.to_string() } else { format!("{qualifier}::{name}") };
                names.entry(key).or_insert(*index);
            }
        }
        for (position, _) in imports.iter().enumerate() {
            for (name, index) in &builder.scopes[position + 1].own {
                if builtin_kind(name).is_none() {
                    names.entry(name.to_string()).or_insert(*index);
                }
            }
        }
        Self { decls: builder.decls, names }
    }

    /// Whether a value of `ty` may be used from another task. Each type
    /// parameter `ty` depends on is added to `params`: the answer holds only if
    /// they are task-safe too.
    pub fn is_task_safe(&self, ty: &Type, params: &mut HashSet<String>) -> Result<(), UnsafePath> {
        let unsafe_here = |kind| Err(UnsafePath { kind, member: None });
        match ty {
            Type::Generic(name) => {
                params.insert(name.clone());
                Ok(())
            }
            Type::Struct(name, args) | Type::Enum(name, args) => {
                match self.names.get(name) {
                    Some(index) => {
                        if let Some(path) =
                            self.reachable(*index).find_map(|decl| self.decls[decl].unsafe_member.as_ref())
                        {
                            return Err(path.clone());
                        }
                    }
                    None => {
                        if let Some(kind) = builtin_kind(name) {
                            return unsafe_here(kind);
                        }
                    }
                }
                // What became a `Box<dyn Trait>` or an `Arc<dyn Trait>` was
                // checked there.
                if crate::dyn_owner(ty).is_some() {
                    return Ok(());
                }
                args.iter().try_for_each(|arg| self.is_task_safe(arg, params))
            }
            Type::Borrow { ty, .. } | Type::Slice(ty) => self.is_task_safe(ty, params),
            Type::Tuple(items) | Type::Array(items) => {
                items.iter().try_for_each(|item| self.is_task_safe(item, params))
            }
            Type::Dyn(_) => unsafe_here(UnsafeKind::Dyn),
            Type::RawPointer { .. } => unsafe_here(UnsafeKind::RawPointer),
            Type::Fn(_, _, None, _, false) => unsafe_here(UnsafeKind::Function),
            _ => Ok(()),
        }
    }

    /// Whether `ty` is a borrow or holds one. Its type parameters go to
    /// `params`, as in [`TaskTypes::is_task_safe`].
    pub fn holds_borrow(&self, ty: &Type, params: &mut HashSet<String>) -> bool {
        match ty {
            Type::Generic(name) => {
                params.insert(name.clone());
                false
            }
            Type::Borrow { .. } => true,
            Type::Struct(name, args) | Type::Enum(name, args) => {
                self.names.get(name).map_or_else(
                    || is_generator(name),
                    |index| self.reachable(*index).any(|decl| self.decls[decl].holds_borrow),
                ) || args.iter().any(|arg| self.holds_borrow(arg, params))
            }
            Type::Slice(ty) => self.holds_borrow(ty, params),
            Type::Tuple(items) | Type::Array(items) => items.iter().any(|item| self.holds_borrow(item, params)),
            _ => false,
        }
    }

    /// Whether a value of `ty` may hold a borrow, counting the ones a closure
    /// without `move` holds.
    pub fn holds_borrow_or_fn(&self, ty: &Type) -> bool {
        match ty {
            Type::Fn(..) => ty.is_exclusive_fn(),
            Type::Struct(name, args) | Type::Enum(name, args) => {
                self.names.get(name).map_or_else(
                    || is_generator(name),
                    |index| {
                        self.reachable(*index).any(|decl| self.decls[decl].holds_borrow || self.decls[decl].holds_fn)
                    },
                ) || args.iter().any(|arg| self.holds_borrow_or_fn(arg))
            }
            Type::Slice(ty) => self.holds_borrow_or_fn(ty),
            Type::Tuple(items) | Type::Array(items) => items.iter().any(|item| self.holds_borrow_or_fn(item)),
            _ => matches!(ty, Type::Borrow { .. }),
        }
    }

    /// Whether dropping a value of the struct or enum `name` runs a `drop`
    /// method that can reach a borrow in the value: one its fields declare, or
    /// one of its type arguments when `borrowed_args`. A generator may hold any.
    pub fn drop_reaches_borrow(&self, name: &str, borrowed_args: bool) -> bool {
        let Some(index) = self.names.get(name) else {
            return is_generator(name);
        };
        self.reachable(*index).any(|decl| {
            self.decls[decl].holds_generator
                || self.decls[decl].has_drop
                    && (borrowed_args || self.reachable(decl).any(|held| self.decls[held].holds_borrow))
        })
    }

    /// Whether the program or a module it imports declares the type `name`.
    pub fn declares(&self, name: &str) -> bool {
        self.names.contains_key(name)
    }

    /// The type of each field of `ty`, or of each part of its variants, when it
    /// is a declared type with all its arguments.
    pub fn member_types(&self, ty: &Type) -> Option<impl Iterator<Item = (&str, Type)>> {
        let (Type::Struct(name, args) | Type::Enum(name, args)) = ty else { return None };
        let decl = &self.decls[*self.names.get(name)?];
        if decl.params.len() != args.len() {
            return None;
        }
        let args: HashMap<String, Type> = decl.params.iter().cloned().zip(args.iter().cloned()).collect();
        Some(decl.members.iter().map(move |(name, ty)| (name.as_str(), substitute_once(ty, &args))))
    }

    /// The type of `field` in a struct of type `ty`.
    pub fn field_type(&self, ty: &Type, field: &str) -> Option<Type> {
        self.member_types(ty)?.find(|(name, _)| *name == field).map(|(_, ty)| ty)
    }

    /// Whether `ty`, or anything that a value of it stores, satisfies `holds`.
    /// What a borrow or a pointer is of isn't stored in it.
    pub fn reaches(&self, ty: &Type, holds: &dyn Fn(&Type) -> bool) -> bool {
        self.stores(ty, holds, &mut HashSet::new())
    }

    fn stores(&self, ty: &Type, holds: &dyn Fn(&Type) -> bool, seen: &mut HashSet<usize>) -> bool {
        if holds(ty) {
            return true;
        }
        match ty {
            Type::Tuple(items) | Type::Array(items) => items.iter().any(|item| self.stores(item, holds, seen)),
            Type::Slice(item) => self.stores(item, holds, seen),
            Type::Struct(name, args) | Type::Enum(name, args) => {
                args.iter().any(|arg| self.stores(arg, holds, seen))
                    || self.names.get(name).is_some_and(|index| {
                        seen.insert(*index)
                            && self.decls[*index].members.iter().any(|(_, member)| self.stores(member, holds, seen))
                    })
            }
            _ => false,
        }
    }

    /// `root` and every declaration its fields lead to.
    fn reachable(&self, root: usize) -> impl Iterator<Item = usize> + '_ {
        let mut seen = HashSet::from([root]);
        let mut pending = vec![root];
        std::iter::from_fn(move || {
            let next = pending.pop()?;
            pending.extend(self.decls[next].fields.iter().rev().filter(|field| seen.insert(**field)));
            Some(next)
        })
    }
}

/// Whether the struct or enum `name`, declared by `item` in `module`, has a
/// `drop` method, there or in a `methods` block.
fn declares_drop(module: &Module, name: &str, item: &Item) -> bool {
    let has_drop = |methods: &[ast::FnDecl]| methods.iter().any(|method| method.name == "drop");
    let declared = match item {
        Item::Struct(decl) => has_drop(&decl.methods),
        Item::Enum(decl) => has_drop(&decl.methods),
        _ => false,
    };
    declared
        || module.items.iter().any(|item| match item {
            Item::Methods(block) => match &block.target {
                Ty::Path(path, _) | Ty::Generic { path, .. } => {
                    path.last().is_some_and(|last| last == name) && has_drop(&block.methods)
                }
                _ => false,
            },
            _ => false,
        })
}

pub(crate) fn is_marked(attrs: &[ast::Attribute]) -> bool {
    attrs.iter().any(|attr| attr.name == "task_safe")
}

/// The generic calls of a module, by call expression: a function whose body is
/// inferred twice records its calls again. The flag tells a call from the
/// coercion of its result to `&dyn Trait`.
pub(crate) type GenericCalls = HashMap<(NodeId, bool), GenericCall>;
