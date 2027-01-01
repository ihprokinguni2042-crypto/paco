//! Resolves concrete struct/enum layouts from a `Module`'s declarations, for
//! backends that need to compute field/variant offsets and field types
//! (task 4.4). Generic structs/enums are monomorphized lazily, one `Layout`
//! per distinct `(name, type_args)` instantiation, cached in `RefCell`-backed
//! maps since codegen only ever borrows `TypeLayouts` immutably.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use paco_span::{Node, NodeMap};
use paco_syntax::ast::{
    EnumDecl, GenericParam, GenericParamKind, Item, MethodsBlock, Module, StructDecl, Ty, generic_names,
};
use paco_types::{
    ConstExpr, Dim, EnumRepr, IntWidth, ReprSpec, Type, enum_repr, enum_repr_spec, module_consts, names_autodiff_trait,
    struct_repr, substitute_generics,
};

use crate::impls::{ImplTable, has_projection};
use crate::layout::{Layout, align_up, scalar_layout, struct_layout};

const DISCRIMINANT_SIZE: u64 = 8;

fn qualify(qualifier: &str, name: &str) -> String {
    if qualifier.is_empty() { name.to_string() } else { format!("{qualifier}::{name}") }
}

fn collect_decls<'a>(
    module: &'a Module,
    qualifier: &str,
    struct_decls: &mut HashMap<String, &'a StructDecl>,
    enum_decls: &mut HashMap<String, &'a EnumDecl>,
) {
    for item in &module.items {
        match item {
            Item::Struct(decl) => {
                struct_decls.insert(qualify(qualifier, &decl.name), decl);
            }
            Item::Enum(decl) => {
                enum_decls.insert(qualify(qualifier, &decl.name), decl);
            }
            _ => {}
        }
    }
}

/// Unlike `TypeRegistry`/`paco-types`' own import handling, this registers
/// *every* struct/enum an imported module declares, `pub` or not: a
/// private type can still be structurally referenced by a public one's
/// field (e.g. `stdlib::core`'s private `MapEntry<K, V>` inside `Map<K, V>`'s
/// public `entries: Vec<MapEntry<K, V>>`), and layout computation — unlike
/// name resolution — has no visibility boundary to enforce; it only
/// resolves types the type-checker already validated.
fn collect_imported_decls<'a>(
    module: &'a Module,
    qualifier: &str,
    struct_decls: &mut HashMap<String, &'a StructDecl>,
    enum_decls: &mut HashMap<String, &'a EnumDecl>,
) {
    for item in &module.items {
        match item {
            Item::Struct(decl) => {
                struct_decls.entry(qualify(qualifier, &decl.name)).or_insert(decl);
                struct_decls.entry(decl.name.clone()).or_insert(decl);
            }
            Item::Enum(decl) => {
                enum_decls.entry(qualify(qualifier, &decl.name)).or_insert(decl);
                enum_decls.entry(decl.name.clone()).or_insert(decl);
            }
            _ => {}
        }
    }
}

/// For each name, the shortest name of the same declaration.
fn shortest_names<T: Node>(decls: &HashMap<String, &T>) -> HashMap<String, String> {
    let mut shortest: NodeMap<&String> = NodeMap::new();
    for (name, decl) in decls {
        let best = shortest.get_or_insert_with(*decl, || name);
        if (name.len(), name) < (best.len(), best) {
            *best = name;
        }
    }
    decls.iter().map(|(name, decl)| (name.clone(), shortest.get(*decl).map_or(name, |best| *best).clone())).collect()
}

/// No RFC specifies a concrete number (RFC 0020, shape generics's own "configurable cap"
/// precedent doesn't either) — this is a deliberately generous default that
/// only exists to turn runaway recursive-generic construction into a clear
/// error instead of unbounded memory growth. `with_max_instantiations`
/// overrides it per `TypeLayouts` instance.
const DEFAULT_MAX_INSTANTIATIONS_PER_ITEM: usize = 4096;

type InstantiationKey = (String, Vec<Type>);

#[derive(Clone)]
struct StructInfo {
    layout: Layout,
    fields: HashMap<String, (Type, u64)>,
    live_offset: Option<u64>,
}

#[derive(Clone)]
struct EnumInfo {
    layout: Layout,
    variants: HashMap<String, Vec<(Type, u64)>>,
    variant_index: HashMap<String, u64>,
    live_offset: Option<u64>,
}

/// A type with a user `drop` carries a hidden byte that construction sets,
/// so zero-filled storage that never held a value is never dropped.
const LIVE_FIELD: &str = "#live";

/// What a block's `Type<A, B>` calls each of the type's parameters.
fn target_params(target: &Ty) -> Vec<String> {
    let Ty::Generic { args, .. } = target else { return Vec::new() };
    args.iter()
        .map(|arg| match arg {
            Ty::Path(path, _) => path.join("::"),
            _ => String::new(),
        })
        .collect()
}

/// Each struct `module` gives a `methods T: autodiff::Differentiable` block.
fn differentiable_blocks<'a>(
    module: &'a Module,
    struct_decls: &HashMap<String, &'a StructDecl>,
) -> Vec<(&'a StructDecl, &'a MethodsBlock)> {
    let own = |name: &str| {
        module.items.iter().find_map(|item| match item {
            Item::Struct(decl) if decl.name == name => Some(decl),
            _ => None,
        })
    };
    let blocks = module.items.iter().filter_map(|item| {
        let Item::Methods(block) = item else { return None };
        let Some(Ty::Path(name, _)) = &block.trait_ref else { return None };
        let (Ty::Path(path, _) | Ty::Generic { path, .. }) = &block.target else { return None };
        if !names_autodiff_trait(module, name, "Differentiable") {
            return None;
        }
        let bare = if let [name] = &path[..] { own(name) } else { None };
        let decl = bare.or_else(|| struct_decls.get(&path.join("::")).copied())?;
        Some((decl, block))
    });
    blocks.collect()
}

fn declares_drop(methods: &[paco_syntax::ast::FnDecl]) -> bool {
    methods.iter().any(|method| method.name == "drop")
}

#[derive(Clone)]
pub struct TypeLayouts<'a> {
    struct_decls: HashMap<String, &'a StructDecl>,
    enum_decls: HashMap<String, &'a EnumDecl>,
    /// Enums with a `#[repr]`, by declaration.
    enum_reprs: NodeMap<EnumRepr>,
    extra_drops: HashSet<String>,
    /// The blocks `methods T: autodiff::Differentiable`, by `T`'s declaration.
    differentiable: NodeMap<&'a MethodsBlock>,
    /// The one name `canonical` uses for each struct and enum name.
    canonical_names: HashMap<String, String>,
    struct_cache: RefCell<HashMap<InstantiationKey, StructInfo>>,
    enum_cache: RefCell<HashMap<InstantiationKey, EnumInfo>>,
    struct_in_progress: RefCell<HashSet<InstantiationKey>>,
    enum_in_progress: RefCell<HashSet<InstantiationKey>>,
    max_instantiations: usize,
    /// The module of the declaration whose field types are being resolved:
    /// it writes its own types without a qualifier.
    declaring_module: RefCell<Option<String>>,
    /// The associated types of every module, for a field like `Option<I::Item>`.
    impls: Option<Arc<ImplTable<'a>>>,
}

impl<'a> TypeLayouts<'a> {
    pub fn from_module(module: &'a Module) -> Self {
        Self::from_module_with_imports(module, &[])
    }

    pub fn from_module_with_imports(module: &'a Module, imports: &[(String, &'a Module)]) -> Self {
        let mut struct_decls = HashMap::new();
        let mut enum_decls = HashMap::new();
        collect_decls(module, "", &mut struct_decls, &mut enum_decls);
        for (qualifier, imported_module) in imports {
            collect_imported_decls(imported_module, qualifier, &mut struct_decls, &mut enum_decls);
        }
        let extra_drops = std::iter::once(module)
            .chain(imports.iter().map(|(_, imported)| *imported))
            .flat_map(|module| &module.items)
            .filter_map(|item| match item {
                Item::Methods(block) if declares_drop(&block.methods) => match &block.target {
                    Ty::Path(path, _) | Ty::Generic { path, .. } => path.last().cloned(),
                    _ => None,
                },
                _ => None,
            })
            .collect();
        let mut differentiable = NodeMap::new();
        for module in std::iter::once(module).chain(imports.iter().map(|(_, imported)| *imported)) {
            for (decl, block) in differentiable_blocks(module, &struct_decls) {
                differentiable.insert(decl, block);
            }
        }
        let mut enum_reprs = NodeMap::new();
        for module in std::iter::once(module).chain(imports.iter().map(|(_, imported)| *imported)) {
            let consts = module_consts(module);
            for item in &module.items {
                if let Item::Enum(decl) = item
                    && let Ok(Some(repr)) = enum_repr(decl, &consts)
                {
                    enum_reprs.insert(decl, repr);
                }
            }
        }
        let mut canonical_names = shortest_names(&struct_decls);
        canonical_names.extend(shortest_names(&enum_decls));
        Self {
            canonical_names,
            struct_decls,
            enum_decls,
            enum_reprs,
            extra_drops,
            differentiable,
            struct_cache: RefCell::new(HashMap::new()),
            enum_cache: RefCell::new(HashMap::new()),
            struct_in_progress: RefCell::new(HashSet::new()),
            enum_in_progress: RefCell::new(HashSet::new()),
            max_instantiations: DEFAULT_MAX_INSTANTIATIONS_PER_ITEM,
            declaring_module: RefCell::new(None),
            impls: None,
        }
    }

    pub fn with_max_instantiations(mut self, max: usize) -> Self {
        self.max_instantiations = max;
        self
    }

    pub fn has_struct(&self, name: &str) -> bool {
        self.struct_decls.contains_key(name) || prelude_struct_ty(name).is_some()
    }

    pub fn struct_layout(&self, name: &str, type_args: &[Type]) -> Layout {
        self.struct_info(name, type_args).layout
    }

    pub fn struct_field(&self, name: &str, type_args: &[Type], field: &str) -> (Type, u64) {
        self.struct_info(name, type_args)
            .fields
            .get(field)
            .unwrap_or_else(|| panic!("unknown field `{name}.{field}`"))
            .clone()
    }

    /// Elements in declaration order, each at its natural alignment.
    pub fn tuple_layout(&self, items: &[Type]) -> Layout {
        let fields: Vec<(String, Layout)> =
            items.iter().enumerate().map(|(index, item)| (index.to_string(), self.layout_of(item))).collect();
        struct_layout(&fields, ReprSpec::C)
    }

    pub fn tuple_field(&self, items: &[Type], index: usize) -> (Type, u64) {
        let offset = self.tuple_layout(items).fields[index].offset;
        (items[index].clone(), offset)
    }

    pub fn enum_layout(&self, name: &str, type_args: &[Type]) -> Layout {
        self.enum_info(name, type_args).layout
    }

    pub fn enum_variant_field(&self, name: &str, type_args: &[Type], variant: &str, index: usize) -> (Type, u64) {
        self.enum_info(name, type_args)
            .variants
            .get(variant)
            .unwrap_or_else(|| panic!("unknown variant `{name}::{variant}`"))[index]
            .clone()
    }

    /// Offset of the hidden liveness byte of a type with a user `drop`.
    pub fn live_offset(&self, ty: &Type) -> Option<u64> {
        match ty {
            Type::Struct(name, args) if self.struct_decls.contains_key(name) => {
                self.struct_info(name, args).live_offset
            }
            Type::Enum(name, args) => self.enum_info(name, args).live_offset,
            _ => None,
        }
    }

    fn has_drop(&self, name: &str, methods: &[paco_syntax::ast::FnDecl]) -> bool {
        declares_drop(methods) || self.extra_drops.contains(name.rsplit("::").next().unwrap_or(name))
    }

    fn enum_repr(&self, name: &str) -> Option<&EnumRepr> {
        self.enum_reprs.get(*self.enum_decls.get(name)?)
    }

    /// The integer type an enum with a `#[repr]` is stored as.
    pub fn enum_repr_width(&self, ty: &Type) -> Option<IntWidth> {
        let Type::Enum(name, _) = ty else { return None };
        self.enum_repr(name).map(|repr| repr.width)
    }

    /// The integer type of the tag at the start of an enum.
    pub fn enum_tag_width(&self, ty: &Type) -> IntWidth {
        self.enum_repr_width(ty).unwrap_or(IntWidth::I64)
    }

    /// The type `ty`, written in the module imported as `qualifier` (empty
    /// for the entry module), names.
    pub fn resolve_in(&self, qualifier: &str, ty: &Ty) -> Type {
        match ty {
            Ty::Path(path, span) if !qualifier.is_empty() && path.len() == 1 => {
                let qualified = vec![qualify(qualifier, &path[0])];
                if self.struct_decls.contains_key(&qualified[0]) || self.enum_decls.contains_key(&qualified[0]) {
                    return self.resolve_ty_template(&Ty::Path(qualified, *span), &[]);
                }
                self.resolve_ty_template(ty, &[])
            }
            Ty::RawPointer { mutable, ty, .. } => {
                Type::RawPointer { mutable: *mutable, ty: Box::new(self.resolve_in(qualifier, ty)) }
            }
            Ty::Fn { params, return_ty, extern_abi, is_unsafe, is_move, .. } => Type::Fn(
                params.iter().map(|param| self.resolve_in(qualifier, param)).collect(),
                Box::new(return_ty.as_ref().map_or(Type::Unit, |ret| self.resolve_in(qualifier, ret))),
                extern_abi.clone(),
                *is_unsafe,
                *is_move,
            ),
            Ty::Never(_) => Type::Never,
            _ => self.resolve_ty_template(ty, &[]),
        }
    }

    /// The bits of `variant`'s tag, sign-extended to 64 when the tag is signed.
    pub fn enum_variant_index(&self, name: &str, type_args: &[Type], variant: &str) -> u64 {
        *self
            .enum_info(name, type_args)
            .variant_index
            .get(variant)
            .unwrap_or_else(|| panic!("unknown variant `{name}::{variant}`"))
    }

    /// Field types and offsets in declaration order.
    pub fn struct_fields(&self, name: &str, type_args: &[Type]) -> Vec<(Type, u64)> {
        let info = self.struct_info(name, type_args);
        let Some(decl) = self.struct_decls.get(name) else {
            return prelude_struct_fields(name).into_iter().map(|(_, ty, offset)| (ty, offset)).collect();
        };
        decl.fields.iter().map(|field| info.fields[&field.name].clone()).collect()
    }

    /// Field names and types in declaration order.
    pub fn struct_field_list(&self, name: &str, type_args: &[Type]) -> Vec<(String, Type)> {
        let info = self.struct_info(name, type_args);
        match self.struct_decls.get(name) {
            Some(decl) => {
                decl.fields.iter().map(|field| (field.name.clone(), info.fields[&field.name].0.clone())).collect()
            }
            None => prelude_struct_fields(name).into_iter().map(|(field, ty, _)| (field.to_string(), ty)).collect(),
        }
    }

    /// The `type Tangent = ...;` of the struct, or of its `Differentiable`
    /// block, with the struct's type arguments applied.
    pub fn struct_tangent(&self, name: &str, type_args: &[Type]) -> Option<Type> {
        let decl = self.struct_decls.get(name)?;
        let block = self.differentiable.get(*decl);
        let (members, generics) = match block {
            Some(block) => (&block.assoc_types, target_params(&block.target)),
            None => (&decl.assoc_types, generic_names(&decl.generics)),
        };
        let declared = members.iter().find(|item| item.name == "Tangent")?.default.as_ref()?;
        let substitutions: HashMap<String, Type> = generics.iter().cloned().zip(type_args.iter().cloned()).collect();
        let template = self.resolve_ty_template(declared, &generics);
        // A `T::Tangent` is the block's to name, so the table has it resolved.
        let owner = || Type::Struct(name.to_string(), type_args.to_vec());
        let named = self.impls.as_ref().filter(|_| has_projection(&template));
        named.and_then(|impls| impls.tangent(&owner())).or_else(|| Some(substitute_generics(&template, &substitutions)))
    }

    /// `ty` with one name for each struct and enum, whichever module's name for
    /// it `ty` was written with: `Item` and `a::Item` are the same type.
    pub fn canonical(&self, ty: &Type) -> Type {
        let name_of = |name: &String| self.canonical_names.get(name).unwrap_or(name).clone();
        let all = |items: &[Type]| items.iter().map(|item| self.canonical(item)).collect();
        match ty {
            Type::Struct(name, args) => Type::Struct(name_of(name), all(args)),
            Type::Enum(name, args) => Type::Enum(name_of(name), all(args)),
            Type::Tuple(items) => Type::Tuple(all(items)),
            Type::Array(args) => Type::Array(all(args)),
            Type::Pack(items) => Type::Pack(all(items)),
            Type::Slice(item) => Type::Slice(Box::new(self.canonical(item))),
            Type::Borrow { mutable, ty } => Type::Borrow { mutable: *mutable, ty: Box::new(self.canonical(ty)) },
            Type::RawPointer { mutable, ty } => {
                Type::RawPointer { mutable: *mutable, ty: Box::new(self.canonical(ty)) }
            }
            Type::Fn(params, ret, abi, is_unsafe, is_move) => {
                Type::Fn(all(params), Box::new(self.canonical(ret)), abi.clone(), *is_unsafe, *is_move)
            }
            _ => ty.clone(),
        }
    }

    /// Whether two names (one qualified by its module, one not) declare the
    /// same struct.
    pub fn same_struct(&self, left: &str, right: &str) -> bool {
        left == right
            || matches!((self.struct_decls.get(left), self.struct_decls.get(right)), (Some(left), Some(right)) if std::ptr::eq(*left, *right))
    }

    /// The bare name of the type `name`, when `module` declares it.
    pub fn declared_in<'n>(&self, name: &str, module: &'n Module) -> Option<&'n str> {
        module.items.iter().find_map(|item| match item {
            Item::Struct(decl) if self.struct_decls.get(name).is_some_and(|found| std::ptr::eq(*found, decl)) => {
                Some(decl.name.as_str())
            }
            Item::Enum(decl) if self.enum_decls.get(name).is_some_and(|found| std::ptr::eq(*found, decl)) => {
                Some(decl.name.as_str())
            }
            _ => None,
        })
    }

    pub fn is_union(&self, name: &str) -> bool {
        self.struct_decls.get(name).is_some_and(|decl| decl.is_union)
    }

    /// Whether the struct `name` is `#[repr(packed)]`.
    pub fn is_packed(&self, name: &str) -> bool {
        self.struct_decls.get(name).is_some_and(|decl| struct_repr(decl).is_ok_and(|spec| spec.packed))
    }

    pub fn struct_has_method(&self, name: &str, method: &str) -> bool {
        self.struct_decls.get(name).is_some_and(|decl| decl.methods.iter().any(|function| function.name == method))
    }

    pub fn size_of(&self, ty: &Type) -> u64 {
        self.layout_of(ty).size
    }

    pub fn align_of(&self, ty: &Type) -> u64 {
        self.layout_of(ty).align
    }

    /// Variant names in declaration order.
    pub fn enum_variant_names(&self, name: &str) -> Vec<String> {
        self.enum_decls[name].variants.iter().map(|variant| variant.name.clone()).collect()
    }

    /// Each variant's discriminant and payload fields, in declaration order.
    pub fn enum_variants(&self, name: &str, type_args: &[Type]) -> Vec<(u64, Vec<(Type, u64)>)> {
        let info = self.enum_info(name, type_args);
        let decl = self.enum_decls[name];
        decl.variants
            .iter()
            .map(|variant| (info.variant_index[&variant.name], info.variants[&variant.name].clone()))
            .collect()
    }

    /// Hashes into `key` every answer these layouts give about `ty` itself.
    /// The types of its fields only count by name: `key` has them to visit.
    pub fn fingerprint(&self, ty: &Type, key: &mut crate::Fingerprint) {
        let member = |key: &mut crate::Fingerprint, (ty, offset): &(Type, u64)| {
            key.ty(ty);
            key.number(*offset);
        };
        let layout = |key: &mut crate::Fingerprint, layout: &Layout, live: Option<u64>| {
            key.number(layout.size);
            key.number(layout.align);
            key.number(live.map_or(0, |offset| offset + 1));
        };
        match ty {
            Type::Struct(name, _) if !self.has_struct(name) => key.number(0),
            Type::Struct(name, args) => {
                key.number(1);
                key.number(u64::from(self.is_union(name)));
                key.number(u64::from(self.is_packed(name)));
                let info = self.struct_info(name, args);
                layout(key, &info.layout, info.live_offset);
                for ((field, _), placed) in
                    self.struct_field_list(name, args).iter().zip(self.struct_fields(name, args))
                {
                    key.text(field);
                    member(key, &placed);
                }
            }
            Type::Enum(name, args) => {
                key.number(2);
                key.text(self.enum_tag_width(ty).name());
                key.number(u64::from(self.enum_repr_width(ty).is_some()));
                let info = self.enum_info(name, args);
                layout(key, &info.layout, info.live_offset);
                for (variant, (index, fields)) in
                    self.enum_variant_names(name).iter().zip(self.enum_variants(name, args))
                {
                    key.text(variant);
                    key.number(index);
                    key.number(fields.len() as u64);
                    fields.iter().for_each(|field| member(key, field));
                }
            }
            _ => key.number(3),
        }
    }

    fn struct_info(&self, name: &str, type_args: &[Type]) -> StructInfo {
        let key = (name.to_string(), type_args.to_vec());
        if let Some(info) = self.struct_cache.borrow().get(&key) {
            return info.clone();
        }
        if let Some((_, layout)) = prelude_struct_info(name) {
            let info = StructInfo {
                fields: prelude_struct_fields(name)
                    .into_iter()
                    .map(|(field, ty, offset)| (field.to_string(), (ty, offset)))
                    .collect(),
                layout,
                live_offset: None,
            };
            self.struct_cache.borrow_mut().insert(key, info.clone());
            return info;
        }

        if !self.struct_in_progress.borrow_mut().insert(key.clone()) {
            panic!("recursive generic struct layout detected for `{name}` with type arguments {type_args:?}");
        }
        self.check_instantiation_cap(name, type_args, "struct", &self.struct_cache);

        let decl = *self.struct_decls.get(name).unwrap_or_else(|| panic!("unknown struct `{name}` in layout table"));
        let substitutions: HashMap<String, Type> =
            generic_names(&decl.generics).into_iter().zip(type_args.iter().cloned()).collect();

        let field_data: Vec<(String, Type, Layout)> = decl
            .fields
            .iter()
            .map(|field| {
                let template = self.field_template(name, &field.ty, &generic_names(&decl.generics));
                let concrete = self.instantiated(name, &template, &substitutions);
                let layout = self.layout_of(&concrete);
                (field.name.clone(), concrete, layout)
            })
            .collect();
        let mut layout_input: Vec<(String, Layout)> =
            field_data.iter().map(|(name, _, layout)| (name.clone(), layout.clone())).collect();
        let has_drop = self.has_drop(name, &decl.methods);
        if has_drop {
            layout_input.push((LIVE_FIELD.to_string(), scalar_layout(&Type::Bool).expect("bool has a layout")));
        }
        let layout = struct_layout(&layout_input, struct_repr(decl).unwrap_or_default());
        let live_offset = layout.fields.iter().find(|field| field.name == LIVE_FIELD).map(|field| field.offset);
        let fields = layout
            .fields
            .iter()
            .filter(|field_layout| field_layout.name != LIVE_FIELD)
            .map(|field_layout| {
                let (_, ty, _) = field_data
                    .iter()
                    .find(|(name, _, _)| *name == field_layout.name)
                    .expect("struct_layout preserves every input field");
                (field_layout.name.clone(), (ty.clone(), field_layout.offset))
            })
            .collect();

        let info = StructInfo { layout, fields, live_offset };
        self.struct_in_progress.borrow_mut().remove(&key);
        self.struct_cache.borrow_mut().insert(key, info.clone());
        info
    }

    fn enum_info(&self, name: &str, type_args: &[Type]) -> EnumInfo {
        let key = (name.to_string(), type_args.to_vec());
        if let Some(info) = self.enum_cache.borrow().get(&key) {
            return info.clone();
        }

        if !self.enum_in_progress.borrow_mut().insert(key.clone()) {
            panic!("recursive generic enum layout detected for `{name}` with type arguments {type_args:?}");
        }
        self.check_instantiation_cap(name, type_args, "enum", &self.enum_cache);

        let decl = *self.enum_decls.get(name).unwrap_or_else(|| panic!("unknown enum `{name}` in layout table"));
        let declared_align = enum_repr_spec(&decl.attrs).ok().and_then(|spec| spec.align).unwrap_or(1);
        if let Some(repr) = self.enum_repr(name) {
            let names = || decl.variants.iter().map(|variant| variant.name.clone());
            let align = declared_align.max(repr.width.bytes());
            let info = EnumInfo {
                layout: Layout { size: align, align, fields: Vec::new() },
                variants: names().map(|name| (name, Vec::new())).collect(),
                variant_index: names().zip(repr.values.iter().map(|value| *value as u64)).collect(),
                live_offset: None,
            };
            self.enum_in_progress.borrow_mut().remove(&key);
            self.enum_cache.borrow_mut().insert(key, info.clone());
            return info;
        }
        let substitutions: HashMap<String, Type> =
            generic_names(&decl.generics).into_iter().zip(type_args.iter().cloned()).collect();

        let mut max_payload_size = 0u64;
        let mut max_payload_align = 1u64;
        let mut variants: HashMap<String, Vec<(Type, u64)>> = HashMap::new();
        let variant_index =
            decl.variants.iter().enumerate().map(|(index, variant)| (variant.name.clone(), index as u64)).collect();
        for variant in &decl.variants {
            let field_data: Vec<(Type, Layout)> = variant
                .fields
                .types()
                .into_iter()
                .map(|ty| {
                    let template = self.field_template(name, ty, &generic_names(&decl.generics));
                    let concrete = self.instantiated(name, &template, &substitutions);
                    let layout = self.layout_of(&concrete);
                    (concrete, layout)
                })
                .collect();
            let named: Vec<(String, Layout)> =
                field_data.iter().enumerate().map(|(index, (_, layout))| (index.to_string(), layout.clone())).collect();
            let payload = struct_layout(&named, ReprSpec::C);
            max_payload_size = max_payload_size.max(payload.size);
            max_payload_align = max_payload_align.max(payload.align);
            let fields = payload
                .fields
                .iter()
                .map(|field_layout| {
                    let index: usize = field_layout.name.parse().expect("positional field name");
                    (field_data[index].0.clone(), field_layout.offset)
                })
                .collect();
            variants.insert(variant.name.clone(), fields);
        }
        // The payload follows the tag, at the first offset aligned for every variant.
        let payload_offset = align_up(DISCRIMINANT_SIZE, max_payload_align);
        for (_, offset) in variants.values_mut().flatten() {
            *offset += payload_offset;
        }
        let align = max_payload_align.max(DISCRIMINANT_SIZE).max(declared_align);
        let live_offset = self.has_drop(name, &decl.methods).then_some(payload_offset + max_payload_size);
        let size = align_up(payload_offset + max_payload_size + u64::from(live_offset.is_some()), align);

        let info =
            EnumInfo { layout: Layout { size, align, fields: Vec::new() }, variants, variant_index, live_offset };
        self.enum_in_progress.borrow_mut().remove(&key);
        self.enum_cache.borrow_mut().insert(key, info.clone());
        info
    }

    /// Gives the layouts the program's associated types, which a field's type
    /// may name.
    pub fn set_impls(&mut self, impls: Option<Arc<ImplTable<'a>>>) {
        self.impls = impls;
    }

    /// The type of a field of `owner` for the type arguments in `bound`.
    fn instantiated(&self, owner: &str, template: &Type, bound: &HashMap<String, Type>) -> Type {
        match &self.impls {
            Some(impls) => impls.field_type(owner, template, bound.clone()),
            None => substitute_generics(template, bound),
        }
    }

    /// `ty`, the type of a field of `owner`, resolved in the module that
    /// declares `owner`.
    fn field_template(&self, owner: &str, ty: &Ty, generics: &[String]) -> Type {
        let module = owner.rsplit_once("::").map(|(module, _)| module.to_string());
        let previous = self.declaring_module.replace(module);
        let template = self.resolve_ty_template(ty, generics);
        self.declaring_module.replace(previous);
        template
    }

    /// The name `path` has in the declaration tables.
    fn decl_key(&self, path: &[String]) -> String {
        if let ([name], Some(module)) = (path, self.declaring_module.borrow().as_deref()) {
            let qualified = qualify(module, name);
            if self.struct_decls.contains_key(&qualified) || self.enum_decls.contains_key(&qualified) {
                return qualified;
            }
        }
        path.join("::")
    }

    /// Converts an AST field type into a layout `Type` *template*: the
    /// enclosing struct/enum's own generic parameter names become
    /// `Type::Generic`, everything else resolves to a concrete or
    /// still-generic-carrying type immediately. `struct_info`/`enum_info`
    /// substitute the template's `Type::Generic` markers with the caller's
    /// concrete type arguments afterward.
    fn resolve_ty_template(&self, ty: &Ty, generics: &[String]) -> Type {
        match ty {
            Ty::Path(path, _) if path.len() == 1 => {
                if generics.iter().any(|g| g == &path[0]) {
                    return Type::Generic(path[0].clone());
                }
                if let Some(ty) = builtin_ty(&path[0]) {
                    return ty;
                }
                if let Some(ty) = prelude_struct_ty(&path[0]) {
                    return ty;
                }
                let key = self.decl_key(path);
                if self.struct_decls.contains_key(&key) {
                    return Type::Struct(key, Vec::new());
                }
                if self.enum_decls.contains_key(&key) {
                    return Type::Enum(key, Vec::new());
                }
                if is_builtin_handle(&path[0]) {
                    return Type::Struct(path[0].clone(), Vec::new());
                }
                panic!("unknown type `{}` in aggregate layout", path[0]);
            }
            Ty::Path(path, _) => {
                let key = path.join("::");
                if generics.contains(&path[0]) {
                    return Type::Generic(key);
                }
                if self.struct_decls.contains_key(key.as_str()) {
                    return Type::Struct(key, Vec::new());
                }
                if self.enum_decls.contains_key(key.as_str()) {
                    return Type::Enum(key, Vec::new());
                }
                panic!("unknown type `{key}` in aggregate layout");
            }
            Ty::Generic { path, args, .. } => {
                let key = self.decl_key(path);
                let params = match (self.struct_decls.get(key.as_str()), self.enum_decls.get(key.as_str())) {
                    (Some(decl), _) => decl.generics.as_slice(),
                    (_, Some(decl)) => decl.generics.as_slice(),
                    _ if is_builtin_handle(&key) => {
                        if let [Ty::Dyn { .. }] = args.as_slice() {
                            return Type::Struct(paco_types::dyn_owner_name(&key), Vec::new());
                        }
                        return Type::Struct(
                            key,
                            args.iter().map(|arg| self.resolve_ty_template(arg, generics)).collect(),
                        );
                    }
                    _ => panic!("unknown generic type `{key}` in aggregate layout"),
                };
                let arg_templates = self.generic_arg_templates(params, args, generics);
                if self.struct_decls.contains_key(key.as_str()) {
                    return Type::Struct(key, arg_templates);
                }
                Type::Enum(key, arg_templates)
            }
            Ty::Const(..) | Ty::DynDim(_) | Ty::Expand(..) => self.const_arg_template(ty, generics),
            Ty::Slice(elem, _) => Type::Slice(Box::new(self.resolve_ty_template(elem, generics))),
            Ty::Borrow { ty, .. } if matches!(ty.as_ref(), Ty::Dyn { .. }) => paco_types::dyn_pair(),
            Ty::Borrow { mutable, ty, .. } => {
                Type::Borrow { mutable: *mutable, ty: Box::new(self.resolve_ty_template(ty, generics)) }
            }
            Ty::RawPointer { mutable, ty, .. } => {
                Type::RawPointer { mutable: *mutable, ty: Box::new(self.resolve_ty_template(ty, generics)) }
            }
            Ty::Array(args, _) => {
                Type::array(self.resolve_ty_template(&args[0], generics), paco_types::written_len(&args[1], generics))
            }
            Ty::Tuple(items, _) if items.is_empty() => Type::Unit,
            Ty::Tuple(items, _) => {
                Type::Tuple(items.iter().map(|item| self.resolve_ty_template(item, generics)).collect())
            }
            Ty::Fn { params, return_ty, extern_abi, is_unsafe, is_move, .. } => Type::Fn(
                params.iter().map(|param| self.resolve_ty_template(param, generics)).collect(),
                Box::new(return_ty.as_ref().map_or(Type::Unit, |ret| self.resolve_ty_template(ret, generics))),
                extern_abi.clone(),
                *is_unsafe,
                *is_move,
            ),
            _ => panic!("aggregate layout for this field type is not implemented yet: {ty:?}"),
        }
    }

    fn generic_arg_templates(&self, params: &[GenericParam], args: &[Ty], generics: &[String]) -> Vec<Type> {
        let params: Vec<&GenericParam> = params.iter().filter(|param| param.takes_argument()).collect();
        let mut out = Vec::with_capacity(params.len());
        for (index, param) in params.iter().enumerate() {
            match param.kind {
                GenericParamKind::ConstPack(_) => {
                    let rest = args.get(index..).unwrap_or(&[]);
                    if let [Ty::Expand(name, _)] = rest {
                        out.push(Type::Generic(name.clone()));
                    } else {
                        out.push(Type::Pack(rest.iter().map(|arg| self.const_arg_template(arg, generics)).collect()));
                    }
                }
                GenericParamKind::Const(_) => {
                    out.extend(args.get(index).map(|arg| self.const_arg_template(arg, generics)));
                }
                _ => out.extend(args.get(index).map(|arg| self.resolve_ty_template(arg, generics))),
            }
        }
        out
    }

    /// Dimensions never change a layout; a literal keeps its value so the
    /// field's type stays exact, anything else becomes a parameter or `Dyn`.
    fn const_arg_template(&self, ty: &Ty, generics: &[String]) -> Type {
        match ty {
            Ty::Expand(name, _) if generics.contains(name) => Type::Generic(name.clone()),
            Ty::Path(path, _) if path.len() == 1 && generics.contains(&path[0]) => Type::Generic(path[0].clone()),
            Ty::Const(expr, _) => match expr.as_ref() {
                paco_syntax::ast::Expr::Literal(paco_syntax::ast::Literal::Int(value), _) => {
                    Type::Dim(Dim::Const(ConstExpr::lit(*value as i64)))
                }
                _ => Type::Dim(Dim::Dyn),
            },
            _ => Type::Dim(Dim::Dyn),
        }
    }

    /// The type a declaration without type parameters writes as `ty`.
    pub(crate) fn written_ty(&self, ty: &Ty) -> Type {
        self.resolve_ty_template(ty, &[])
    }

    /// The size and alignment a vtable records for `ty`.
    pub fn size_align(&self, ty: &Type) -> (u64, u64) {
        let layout = self.layout_of(ty);
        (layout.size, layout.align)
    }

    fn layout_of(&self, ty: &Type) -> Layout {
        if let Some(layout) = scalar_layout(ty) {
            return layout;
        }
        match ty {
            Type::Struct(name, _) if !self.has_struct(name) && is_builtin_handle(name) => {
                Layout { size: 8, align: 8, fields: Vec::new() }
            }
            Type::Struct(name, args) => self.struct_layout(name, args),
            Type::Enum(name, args) => self.enum_layout(name, args),
            Type::Tuple(items) => self.tuple_layout(items),
            Type::Array(args) => {
                let elem = self.layout_of(&args[0]);
                // Bounded, so that no sum of sizes overflows before `arrays::check`.
                let size = elem.size.saturating_mul(crate::arrays::elements(ty)).min(1 << 40);
                Layout { size, align: elem.align, fields: Vec::new() }
            }
            Type::Generic(name) => {
                panic!("unresolved generic type parameter `{name}` in aggregate layout (substitution bug)")
            }
            _ => panic!("aggregate layout for this field type is not implemented yet: {ty:?}"),
        }
    }

    fn check_instantiation_cap<V>(
        &self,
        name: &str,
        type_args: &[Type],
        kind: &str,
        cache: &RefCell<HashMap<InstantiationKey, V>>,
    ) {
        let count = cache.borrow().keys().filter(|(cached_name, _)| cached_name == name).count();
        if count >= self.max_instantiations {
            panic!(
                "generic {kind} `{name}` exceeded the instantiation cap ({} distinct sets of type \
                 arguments) while instantiating it with {type_args:?}; this usually means a type \
                 parameter is unexpectedly unbounded (e.g. unbounded recursive generic construction), \
                 not that `{name}` legitimately needs this many instantiations",
                self.max_instantiations
            );
        }
    }
}

pub(crate) fn is_builtin_handle(name: &str) -> bool {
    matches!(
        name,
        "Box"
            | "Rc"
            | "Arc"
            | "Cell"
            | "RefCell"
            | "Mutex"
            | "RwLock"
            | "Sender"
            | "Receiver"
            | "JoinHandle"
            | "Generator"
            | "LendingGenerator"
            | "TcpListener"
            | "TcpStream"
    ) || crate::glue::CellGuard::named(name).is_some()
}

fn builtin_ty(name: &str) -> Option<Type> {
    Some(match name {
        "i8" => Type::Int(IntWidth::I8),
        "i16" => Type::Int(IntWidth::I16),
        "i32" => Type::Int(IntWidth::I32),
        "i64" => Type::Int(IntWidth::I64),
        "u8" => Type::Int(IntWidth::U8),
        "u16" => Type::Int(IntWidth::U16),
        "u32" => Type::Int(IntWidth::U32),
        "u64" => Type::Int(IntWidth::U64),
        "char" => Type::Char,
        name if paco_types::FloatWidth::from_name(name).is_some() => {
            Type::Float(paco_types::FloatWidth::from_name(name).expect("checked"))
        }
        "bool" => Type::Bool,
        "string" => Type::String,
        // `type` (`phase-9-comptime` Decision 5) never has a runtime
        // representation — any compiled code path that could actually
        // read/write a `type`-typed field or parameter is already a
        // compile error (`paco-types`' own `requires_comptime` check), so
        // this placeholder layout is only ever computed for the
        // compiler's own static aggregate-layout analysis of a prelude
        // struct/method that happens to mention `type` (e.g. `FieldInfo`),
        // never exercised by an actual running program.
        "type" => Type::TypeValue(Box::new(Type::Unknown)),
        _ => return None,
    })
}

fn prelude_struct_ty(name: &str) -> Option<Type> {
    match name {
        "SendError" | "RecvError" | "TaskPanic" | "Box#dyn" | "Rc#dyn" | "Arc#dyn" => {
            Some(Type::Struct(name.to_string(), Vec::new()))
        }
        _ => None,
    }
}

fn prelude_struct_fields(name: &str) -> Vec<(&'static str, Type, u64)> {
    match name {
        "TaskPanic" => vec![("message", Type::String, 0), ("cancelled", Type::Bool, 16)],
        // The value or its counted block, then the vtable.
        "Box#dyn" | "Rc#dyn" | "Arc#dyn" => {
            let address = Type::RawPointer { mutable: false, ty: Box::new(Type::Unit) };
            vec![("0", address.clone(), 0), ("1", address, 8)]
        }
        _ => Vec::new(),
    }
}

fn prelude_struct_info(name: &str) -> Option<(Type, Layout)> {
    let fields = prelude_struct_fields(name);
    let size = fields
        .iter()
        .map(|(_, ty, offset)| offset + crate::scalar_layout(ty).map_or(8, |layout| layout.size))
        .max()
        .unwrap_or(0);
    let layout = Layout {
        size,
        align: if fields.is_empty() { 1 } else { 8 },
        fields: fields
            .iter()
            .map(|(name, _, offset)| crate::FieldLayout { name: name.to_string(), offset: *offset })
            .collect(),
    };
    prelude_struct_ty(name).map(|ty| (ty, layout))
}
