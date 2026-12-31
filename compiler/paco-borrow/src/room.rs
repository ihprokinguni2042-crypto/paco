//! Whether a value has room for a borrow of what a call was given.
//!
//! A call may store what it borrows in what it was given a `&mut` of. Types
//! have no lifetimes to say so, but they say what can't be stored: a struct
//! whose one borrow is a `&string` never holds the `&mut i64` of an argument.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use paco_syntax::ast::{Ty, UNIQUE_NAME_MARKER};

use super::{GENERATOR_STATE, Owner, OwnershipState, Program, names_generator, substitute_ty};

/// More types than a signature names, short of the endless ones of a generic
/// type that holds itself with other arguments.
const MOST_TYPES: usize = 4096;

/// The types that a value of a type leads to: what it stores, what its borrows
/// are of, and what those store in turn.
#[derive(Debug, Default)]
pub(super) struct Reach {
    /// By `key`.
    types: HashSet<String>,
    /// Those that a borrow is of.
    borrowed: HashSet<String>,
    /// Those already followed, by `spelling`.
    followed: HashSet<String>,
    /// Whether it holds a function value, which may borrow its captures.
    closures: bool,
    /// Whether the type doesn't say what it leads to.
    unknown: bool,
}

impl Program {
    /// Whether a value of type `holder` can come to hold a borrow that is, or
    /// comes from, an argument of type `given`.
    pub(super) fn has_room_for(&self, holder: &Ty, given: Option<&Ty>) -> bool {
        let Some(given) = given else { return true };
        let (holder, given) = (self.reach(holder), self.reach(given));
        holder.unknown || holder.closures || given.unknown || !holder.borrowed.is_disjoint(&given.types)
    }

    /// Whether a value of type `holder` can hold a borrow of `owner`. The items
    /// that `xs.iter().filter(|x| **x > least)` leaves in a `Vec<&string>` borrow
    /// neither the closure nor the `i64` it captured.
    pub(super) fn has_room_for_borrow_of(&self, holder: &Ty, owner: &Owner, state: &OwnershipState) -> bool {
        if owner.is_env() {
            let holder = self.reach(holder);
            return holder.unknown || holder.closures;
        }
        let Some(binding) = state.binding_by_id(owner.id).filter(|_| !owner.is_referent()) else { return true };
        self.has_room_for(holder, binding.ty.as_ref())
    }

    fn reach(&self, ty: &Ty) -> Rc<Reach> {
        let spelling = spelling(ty);
        if let Some(known) = self.reached.borrow().get(&spelling) {
            return known.clone();
        }
        let mut reach = Reach::default();
        self.add_reach(ty, &mut reach);
        let reach = Rc::new(reach);
        self.reached.borrow_mut().insert(spelling, reach.clone());
        reach
    }

    fn add_reach(&self, ty: &Ty, reach: &mut Reach) {
        if reach.unknown || !reach.followed.insert(spelling(ty)) {
            return;
        }
        reach.types.insert(key(ty));
        match ty {
            Ty::Borrow { ty, .. } => {
                reach.borrowed.insert(key(ty));
                self.add_reach(ty, reach);
            }
            Ty::Slice(item, _) => self.add_reach(item, reach),
            Ty::Array(args, span) => self.add_reach(&Ty::Slice(Box::new(args[0].clone()), *span), reach),
            Ty::Tuple(items, _) => items.iter().for_each(|item| self.add_reach(item, reach)),
            Ty::Fn { return_ty, extern_abi, .. } => {
                reach.closures |= extern_abi.is_none();
                return_ty.iter().for_each(|ty| self.add_reach(ty, reach));
            }
            Ty::Path(path, span) if *path == ["string"] => {
                // A `string` lends its bytes.
                let byte = Ty::Path(vec!["u8".to_string()], *span);
                self.add_reach(&Ty::Slice(Box::new(byte), *span), reach);
            }
            Ty::Path(path, _) => self.add_named(&path.join("::"), &[], reach),
            Ty::Generic { path, args, .. } => self.add_named(&path.join("::"), args, reach),
            // Only as the argument of a const parameter.
            Ty::Const(..) | Ty::DynDim(_) | Ty::Never(_) => {}
            _ => reach.unknown = true,
        }
        reach.unknown |= reach.followed.len() > MOST_TYPES;
    }

    fn add_named(&self, name: &str, args: &[Ty], reach: &mut Reach) {
        // The hidden field is the one that every generator is registered with.
        if names_generator(name, self) || self.fields.contains_key(&(name.to_string(), GENERATOR_STATE.to_string())) {
            reach.unknown = true;
            return;
        }
        let Some(params) = self.type_params.get(name) else {
            // What is no scalar either is a type parameter, or a type that
            // only the compiler knows.
            reach.unknown |= !is_scalar(name);
            return;
        };
        if params.len() != args.len() {
            reach.unknown = true;
            return;
        }
        for arg in args {
            self.add_reach(arg, reach);
        }
        let bound: HashMap<String, Ty> = params.iter().cloned().zip(args.iter().cloned()).collect();
        let fields = self.fields.iter().filter(|((owner, _), _)| owner == name).map(|(_, ty)| ty);
        let payloads = self.variants.iter().filter(|((owner, _), _)| owner == name).flat_map(|(_, tys)| tys);
        for ty in fields.chain(payloads) {
            self.add_reach(&substitute_ty(ty.clone(), &bound), reach);
        }
    }
}

fn is_number(name: &str) -> bool {
    matches!(name, "byte" | "float")
        || paco_types::IntWidth::from_name(name).is_some()
        || paco_types::FloatWidth::from_name(name).is_some()
}

fn is_scalar(name: &str) -> bool {
    matches!(name, "bool" | "char") || is_number(name)
}

/// `ty` without what two spellings of one type may differ in: spans, the path
/// to a name, the values of const arguments, the width of a number that a
/// literal gives, and whether a borrow is mutable, since a `&mut` lends a `&`.
fn key(ty: &Ty) -> String {
    write(ty, &|path| {
        let name = path.last().and_then(|name| name.rsplit("::").next()).unwrap_or_default();
        let name = name.split(UNIQUE_NAME_MARKER).next().unwrap_or_default();
        if is_number(name) { "number".to_string() } else { name.to_string() }
    })
}

/// `ty` as it is written, without spans.
fn spelling(ty: &Ty) -> String {
    write(ty, &|path| path.join("::"))
}

fn write(ty: &Ty, name: &dyn Fn(&[String]) -> String) -> String {
    let write = |ty: &Ty| write(ty, name);
    let all = |types: &[Ty]| types.iter().map(write).collect::<Vec<_>>().join(", ");
    match ty {
        Ty::Path(path, _) => name(path),
        Ty::Generic { path, args, .. } => format!("{}<{}>", name(path), all(args)),
        Ty::Tuple(items, _) => format!("({})", all(items)),
        Ty::Slice(item, _) => format!("[]{}", write(item)),
        Ty::Array(args, _) => format!("[{}; _]", write(&args[0])),
        Ty::Borrow { ty, .. } => format!("&{}", write(ty)),
        Ty::RawPointer { ty, .. } => format!("*{}", write(ty)),
        Ty::Dyn { trait_path, .. } => format!("dyn {}", name(trait_path)),
        Ty::Fn { params, return_ty, .. } => {
            format!("fn({}) -> {}", all(params), return_ty.as_deref().map_or_else(|| "()".to_string(), write))
        }
        _ => "_".to_string(),
    }
}
