//! Whether a value has room for a borrow of what a call was given.
//!
//! A call may store what it borrows in what it was given a `&mut` of. Types
//! have no lifetimes to say so, but they say what can't be stored: a struct
//! whose one borrow is a `&string` never holds the `&mut i64` of an argument.

use std::collections::HashSet;
use std::rc::Rc;

use paco_syntax::ast::UNIQUE_NAME_MARKER;
use paco_types::{IntWidth, Type};

use super::{Owner, OwnershipState, Program};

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
    /// Those already followed.
    followed: HashSet<Type>,
    /// Whether it holds a function value, which may borrow its captures.
    closures: bool,
    /// Whether the type doesn't say what it leads to.
    unknown: bool,
}

impl Program<'_> {
    /// Whether a value of type `holder` can come to hold a borrow that is, or
    /// comes from, an argument of type `given`.
    pub(super) fn has_room_for(&self, holder: &Type, given: Option<&Type>) -> bool {
        let Some(given) = given else { return true };
        let (holder, given) = (self.reach(holder), self.reach(given));
        holder.unknown || holder.closures || given.unknown || !holder.borrowed.is_disjoint(&given.types)
    }

    /// Whether a value of type `holder` can hold a borrow of `owner`. The items
    /// that `xs.iter().filter(|x| **x > least)` leaves in a `Vec<&string>` borrow
    /// neither the closure nor the `i64` it captured.
    pub(super) fn has_room_for_borrow_of(&self, holder: &Type, owner: &Owner, state: &OwnershipState) -> bool {
        if owner.is_env() {
            let holder = self.reach(holder);
            return holder.unknown || holder.closures;
        }
        let Some(binding) = state.binding_by_id(owner.id).filter(|_| !owner.is_referent()) else { return true };
        self.has_room_for(holder, binding.ty.as_ref())
    }

    fn reach(&self, ty: &Type) -> Rc<Reach> {
        if let Some(known) = self.reached.borrow().get(ty) {
            return known.clone();
        }
        let mut reach = Reach::default();
        self.add_reach(ty, &mut reach);
        let reach = Rc::new(reach);
        self.reached.borrow_mut().insert(ty.clone(), reach.clone());
        reach
    }

    fn add_reach(&self, ty: &Type, reach: &mut Reach) {
        if reach.unknown || !reach.followed.insert(ty.clone()) {
            return;
        }
        reach.types.insert(key(ty));
        match ty {
            Type::Borrow { ty, .. } => {
                reach.borrowed.insert(key(ty));
                self.add_reach(ty, reach);
            }
            Type::Slice(item) => self.add_reach(item, reach),
            Type::Array(args) => self.add_reach(&Type::Slice(Box::new(args[0].clone())), reach),
            Type::Tuple(items) => items.iter().for_each(|item| self.add_reach(item, reach)),
            Type::Fn(_, return_ty, extern_abi, ..) => {
                reach.closures |= extern_abi.is_none();
                self.add_reach(return_ty, reach);
            }
            // A `string` lends its bytes.
            Type::String => self.add_reach(&Type::Slice(Box::new(Type::Int(IntWidth::U8))), reach),
            Type::Struct(_, args) | Type::Enum(_, args) => self.add_named(ty, args, reach),
            Type::Int(_)
            | Type::Float(_)
            | Type::Bool
            | Type::Char
            | Type::Unit
            | Type::Never
            | Type::Dim(_)
            | Type::Pack(_)
            | Type::Spread(_) => {}
            _ => reach.unknown = true,
        }
        reach.unknown |= reach.followed.len() > MOST_TYPES;
    }

    fn add_named(&self, ty: &Type, args: &[Type], reach: &mut Reach) {
        let members = self.typed.task_types().member_types(ty);
        if members.is_none() && !self.boxes(ty) {
            reach.unknown = true;
            return;
        }
        args.iter().for_each(|arg| self.add_reach(arg, reach));
        members.into_iter().flatten().for_each(|(_, member)| self.add_reach(&member, reach));
    }
}

/// `ty` without what two spellings of one type may differ in: the path to a
/// name, the values of const arguments, the width of a number that a literal
/// gives, and whether a borrow is mutable, since a `&mut` lends a `&`.
fn key(ty: &Type) -> String {
    let name = |path: &str| {
        let name = path.rsplit("::").next().unwrap_or_default();
        name.split(UNIQUE_NAME_MARKER).next().unwrap_or_default().to_string()
    };
    let all = |types: &[Type]| types.iter().map(key).collect::<Vec<_>>().join(", ");
    match ty {
        Type::Int(_) | Type::Float(_) => "number".to_string(),
        Type::Struct(path, args) | Type::Enum(path, args) if args.is_empty() => name(path),
        Type::Struct(path, args) | Type::Enum(path, args) => format!("{}<{}>", name(path), all(args)),
        Type::Tuple(items) => format!("({})", all(items)),
        Type::Slice(item) => format!("[]{}", key(item)),
        Type::Array(args) => format!("[{}; _]", key(&args[0])),
        Type::Borrow { ty, .. } => format!("&{}", key(ty)),
        Type::RawPointer { ty, .. } => format!("*{}", key(ty)),
        Type::Dyn(path) => format!("dyn {}", name(path)),
        Type::Fn(params, return_ty, ..) => format!("fn({}) -> {}", all(params), key(return_ty)),
        Type::Dim(_) | Type::Pack(_) | Type::Spread(_) | Type::Unknown | Type::Error => "_".to_string(),
        _ => ty.name(),
    }
}
