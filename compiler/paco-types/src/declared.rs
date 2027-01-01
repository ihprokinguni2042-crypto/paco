//! What a module's declarations and those it imports say, for the stages that
//! come after the type checker.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use paco_resolve::LocalId;
use paco_syntax::ast::{self, Ty};
use paco_syntax::generators::Lending;

use crate::{ARRAY_TYPE_NAME, EnumInfo, FunctionSig, SLICE_TYPE_NAME, TraitInfo, Type, TypedModule, named};

/// What a function's source says that its types don't.
#[derive(Clone, Debug, Default)]
pub(crate) struct Spelling {
    /// The names of the parameters a call passes, without the receiver's.
    pub(crate) names: Rc<[String]>,
    pub(crate) lifetimes: Lifetimes,
}

/// The lifetimes written in a signature.
#[derive(Clone, Debug, Default)]
pub struct Lifetimes {
    /// Those in the type of each parameter, the receiver's first.
    params: Vec<Vec<String>>,
    /// Those of the borrows in the return type.
    returned: Vec<String>,
    /// A borrow in the return type has no lifetime.
    elided: bool,
}

impl Lifetimes {
    pub fn of(params: &[ast::Param], return_ty: Option<&Ty>) -> Self {
        let mut lifetimes = Self::default();
        if let Some(ty) = return_ty {
            lifetimes.elided = !outer_lifetimes(ty, &mut lifetimes.returned);
        }
        lifetimes.params = params
            .iter()
            .map(|param| {
                let mut names = Vec::new();
                all_lifetimes(&param.ty, &mut names);
                names
            })
            .collect();
        lifetimes
    }

    /// The lifetimes of the result, when each borrow its type writes has one.
    pub fn returned(&self) -> Option<&[String]> {
        (!self.elided && !self.returned.is_empty()).then_some(&self.returned)
    }

    /// Those of parameter `index`.
    pub fn of_param(&self, index: usize) -> &[String] {
        self.params.get(index).map_or(&[], Vec::as_slice)
    }
}

/// Adds the lifetimes of the borrows that a `ty` holds itself. False when one
/// has none.
fn outer_lifetimes(ty: &Ty, names: &mut Vec<String>) -> bool {
    match ty {
        Ty::Borrow { lifetime, .. } => {
            names.extend(lifetime.clone());
            lifetime.is_some()
        }
        Ty::Generic { args: items, .. } | Ty::Tuple(items, _) => items.iter().all(|item| outer_lifetimes(item, names)),
        Ty::Slice(item, _) => outer_lifetimes(item, names),
        _ => true,
    }
}

fn all_lifetimes(ty: &Ty, names: &mut Vec<String>) {
    match ty {
        Ty::Borrow { lifetime, ty, .. } => {
            names.extend(lifetime.clone());
            all_lifetimes(ty, names);
        }
        Ty::Generic { args: items, .. } | Ty::Tuple(items, _) => {
            items.iter().for_each(|item| all_lifetimes(item, names));
        }
        Ty::Slice(item, _) => all_lifetimes(item, names),
        _ => {}
    }
}

impl FunctionSig {
    /// The type of each parameter, the receiver first and as it is borrowed.
    pub fn all_params(&self) -> Vec<Type> {
        let mut params = self.body_params.clone();
        if let (Some(mutable), Some(first)) = (self.borrowed_receiver(), params.first_mut()) {
            let ty = Box::new(std::mem::replace(first, Type::Unknown));
            *first = Type::Borrow { mutable, ty };
        }
        params
    }

    fn borrowed_receiver(&self) -> Option<bool> {
        self.receiver.as_ref().filter(|receiver| !receiver.by_value).map(|receiver| receiver.mutable)
    }

    /// Whether the first parameter is a borrow, and then whether it is a `&mut`.
    pub fn first_borrow(&self) -> Option<bool> {
        self.borrowed_receiver().or(match self.body_params.first() {
            Some(Type::Borrow { mutable, .. }) => Some(*mutable),
            _ => None,
        })
    }

    /// Parameter `index`, when it isn't the receiver.
    pub fn param(&self, index: usize) -> Option<&Type> {
        self.body_params.get(index)
    }

    pub fn return_ty(&self) -> &Type {
        &self.return_ty
    }

    pub fn lifetimes(&self) -> &Lifetimes {
        &self.written.lifetimes
    }
}

/// The signature of the built-in function that gives the address of a slice.
pub(crate) fn slice_pointer(mutable: bool) -> FunctionSig {
    let item = || Box::new(Type::Generic("T".to_string()));
    let params = vec![Type::Borrow { mutable, ty: Box::new(Type::Slice(item())) }];
    FunctionSig {
        written: Spelling::default(),
        generics: vec!["T".to_string()],
        params: params.clone(),
        body_params: params,
        return_ty: Type::RawPointer { mutable, ty: item() },
        receiver: None,
        requires_unsafe: false,
        requires_comptime: false,
        extern_abi: None,
    }
}

/// The declarations in scope, as [`crate::Program`] had them.
pub(crate) struct Declared {
    pub(crate) copy_types: HashSet<String>,
    pub(crate) detached: HashSet<String>,
    pub(crate) lending: Lending,
    pub(crate) functions: HashMap<String, FunctionSig>,
    pub(crate) methods: HashMap<(String, String), FunctionSig>,
    pub(crate) associated: HashMap<(String, String), FunctionSig>,
    pub(crate) traits: HashMap<String, TraitInfo>,
    pub(crate) enums: HashMap<String, EnumInfo>,
    /// The methods that a shape has without declaring them.
    pub(crate) shape_methods: HashMap<&'static str, FunctionSig>,
    pub(crate) locals: HashMap<LocalId, Type>,
}

impl Declared {
    /// Adds the methods for which the type checker has no signature.
    pub(crate) fn with_intrinsics(mut self) -> Self {
        for (method, mutable) in [("as_ptr", false), ("as_mut_ptr", true)] {
            for owner in [SLICE_TYPE_NAME, ARRAY_TYPE_NAME] {
                self.methods.entry((owner.to_string(), method.to_string())).or_insert_with(|| slice_pointer(mutable));
            }
        }
        self.shape_methods = named::shape_methods();
        self
    }
}

impl TypedModule<'_> {
    /// The types that are `Copy`, by each name they can be written with.
    pub fn copy_types(&self) -> &HashSet<String> {
        &self.declared.copy_types
    }

    /// Whether the items of the iterator type `name` don't borrow it.
    pub fn is_detached(&self, name: &str) -> bool {
        self.declared.detached.contains(name)
    }

    /// The `iter fn`s that lend their items.
    pub fn lending(&self) -> &Lending {
        &self.declared.lending
    }

    pub fn function(&self, name: &str) -> Option<&FunctionSig> {
        self.declared.functions.get(name)
    }

    /// The function `name` of the type `owner`, with a receiver or without.
    pub fn method(&self, owner: &str, name: &str) -> Option<&FunctionSig> {
        let key = (owner.to_string(), name.to_string());
        self.declared.methods.get(&key).or_else(|| self.declared.associated.get(&key))
    }

    /// The type and the name of each method and associated function.
    pub fn method_names(&self) -> impl Iterator<Item = (&str, &str)> {
        let keys = self.declared.methods.keys().chain(self.declared.associated.keys());
        keys.map(|(owner, name)| (owner.as_str(), name.as_str()))
    }

    /// `method` as the trait `name` declares it, over `Self`.
    pub fn trait_method(&self, name: &str, method: &str) -> Option<&FunctionSig> {
        self.declared.traits.get(name)?.method_sigs.get(method)
    }

    /// A method such as `dim`, which every shape has.
    pub fn shape_method(&self, name: &str) -> Option<&FunctionSig> {
        self.declared.shape_methods.get(name)
    }

    pub fn is_variant(&self, owner: &str, name: &str) -> bool {
        self.declared.enums.get(owner).is_some_and(|info| info.variants.iter().any(|variant| variant.name == name))
    }

    /// The name of each variant of each enum.
    pub fn variant_names(&self) -> impl Iterator<Item = &str> {
        self.declared.enums.values().flat_map(|info| &info.variants).map(|variant| variant.name.as_str())
    }

    /// The type a local was declared with. That of a borrowed `self` is what it
    /// points to.
    pub fn type_of_local(&self, id: LocalId) -> Option<&Type> {
        self.declared.locals.get(&id)
    }
}
