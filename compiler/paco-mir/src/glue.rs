//! Backend-independent facts about owning types: which types need drop and
//! clone glue, and the runtime layouts that glue manipulates.

use std::collections::{HashMap, HashSet};

use paco_types::Type;

use crate::arrays;
use crate::{Body, LocalDecl, Operand, Place, Rvalue, Statement, TypeLayouts, mangled_name, scalar_layout};

pub const CELL_COUNT_OFFSET: i32 = 0;
pub const CELL_LOCK_OFFSET: i32 = 8;
pub const CELL_VALUE_OFFSET: i32 = 16;
/// The lock word of a `RefCell` while an `update` runs. Otherwise it is the
/// number of `read`s that run.
pub const REF_CELL_UPDATING: i64 = -1;
/// The lock word of a `Mutex` or an `RwLock` is 0 when nobody holds it, the
/// number of readers, or this while a writer holds it. Every value above is for
/// the runtime (`paco-runtime/src/cell_lock.rs`).
pub const CELL_WRITER: i64 = 1 << 32;
pub const CELL_POISONED_BIT: i64 = 33;
/// `(lock word address, 0 for shared or 1 for exclusive) -> whether it is poisoned`
pub const CELL_LOCK: &str = "paco_rt_cell_lock";
/// `(lock word address, a CellUnlock)`
pub const CELL_UNLOCK: &str = "paco_rt_cell_unlock";
/// A closure value points just past its environment's reference count, at
/// `[thunk, drop_fn, captures...]`.
pub const CLOSURE_HEADER: i64 = 8;
/// The reference count of an environment that is never freed: a stack slot
/// or a static.
pub const STATIC_ENV_COUNT: i64 = -1;
pub const CLOSURE_DROP_FN: i32 = 8;
/// The words of a vtable before its methods: drop glue, size, alignment.
pub const VTABLE_HEADER: usize = 3;
/// Where a trait object that owns its value keeps the vtable's address.
pub const OBJECT_VTABLE_OFFSET: i32 = 8;
pub const SLICE_DATA_OFFSET: i32 = 0;
pub const SLICE_LEN_OFFSET: i32 = 8;

/// The access a running `read` or `update` holds on a cell: a pointer to the
/// cell whose drop gives the access back. A `Mutex` or an `RwLock` is unlocked
/// without its guard when the closure returns, so the guard's drop means that a
/// panic left the closure. No source names its type, and nothing clones it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CellGuard {
    /// One of a `RefCell`'s readers.
    Reader,
    /// A `RefCell`'s `update`.
    Writer,
    /// The `read` of an `RwLock`.
    Shared,
    /// The `read` of a `Mutex`.
    Exclusive,
    /// The `update` of a `Mutex` or an `RwLock`.
    Poisoning,
}

/// What the drop of a guard does to its cell.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CellRelease {
    /// `lock word -= 1`.
    Reader,
    /// `lock word = 0`.
    Writer,
    /// Calls [`CELL_UNLOCK`].
    Unlock(CellUnlock),
}

/// How a `Mutex` or an `RwLock` is unlocked, as [`CELL_UNLOCK`]'s second argument.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CellUnlock {
    Shared = 0,
    Exclusive = 1,
    /// Exclusive, and the cell becomes poisoned.
    Poison = 2,
    /// Exclusive, and the cell is no longer poisoned.
    Clear = 3,
}

impl CellUnlock {
    /// The unlock that `$cell::{op}` names.
    pub fn named(op: &str) -> Option<Self> {
        match op {
            "unlock_shared" => Some(Self::Shared),
            "unlock_exclusive" => Some(Self::Exclusive),
            "unlock_clear" => Some(Self::Clear),
            _ => None,
        }
    }
}

impl CellGuard {
    const ALL: [Self; 5] = [Self::Reader, Self::Writer, Self::Shared, Self::Exclusive, Self::Poisoning];

    fn name(self) -> &'static str {
        match self {
            Self::Reader => "$cell::Reader",
            Self::Writer => "$cell::Writer",
            Self::Shared => "$cell::Shared",
            Self::Exclusive => "$cell::Exclusive",
            Self::Poisoning => "$cell::Poisoning",
        }
    }

    pub(crate) fn named(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|guard| guard.name() == name)
    }

    pub fn of(ty: &Type) -> Option<Self> {
        let Type::Struct(name, _) = ty else { return None };
        Self::named(name)
    }

    pub fn release(self) -> CellRelease {
        match self {
            Self::Reader => CellRelease::Reader,
            Self::Writer => CellRelease::Writer,
            Self::Shared => CellRelease::Unlock(CellUnlock::Shared),
            Self::Exclusive => CellRelease::Unlock(CellUnlock::Exclusive),
            Self::Poisoning => CellRelease::Unlock(CellUnlock::Poison),
        }
    }

    pub fn ty(self) -> Type {
        Type::Struct(self.name().to_string(), Vec::new())
    }
}

/// Whether another task may hold the cell or counted pointer `ty`, or the one
/// it borrows, so its count needs atomic operations. The rest stay in one task (`PACO-E0505`).
pub fn crosses_tasks(ty: &Type) -> bool {
    let name = match ty {
        Type::Borrow { ty, .. } => return crosses_tasks(ty),
        Type::Struct(name, _) => dyn_owner(ty).unwrap_or(name),
        _ => return true,
    };
    !matches!(name, "Rc" | "Cell" | "RefCell")
}

pub fn is_cell(ty: &Type, layouts: &TypeLayouts<'_>) -> bool {
    matches!(ty, Type::Struct(name, _)
        if matches!(name.as_str(), "Rc" | "Arc" | "Cell" | "RefCell" | "Mutex" | "RwLock") && !layouts.has_struct(name))
}

/// What the built-in `Box` type `ty` holds, if it is one.
pub fn boxed<'t>(ty: &'t Type, layouts: &TypeLayouts<'_>) -> Option<&'t Type> {
    match ty {
        Type::Struct(name, args) if name == paco_types::BOX && !layouts.has_struct(name) => args.first(),
        _ => None,
    }
}

/// The pointer (`Box`, `Rc` or `Arc`) of a trait object that owns its value.
pub fn dyn_owner(ty: &Type) -> Option<&str> {
    match ty {
        Type::Struct(name, _) => paco_types::dyn_owner_of(name),
        _ => None,
    }
}

/// Whether `ty` is a suspended `iter fn`, the address of the block that
/// [`crate::generator`] lays out.
pub fn is_generator(ty: &Type, layouts: &TypeLayouts<'_>) -> bool {
    matches!(ty, Type::Struct(name, _) if matches!(name.as_str(), "Generator" | "LendingGenerator") && !layouts.has_struct(name))
}

/// The runtime's `(retain, release)` pair for an opaque concurrency handle.
pub fn handle_fns(ty: &Type, layouts: &TypeLayouts<'_>) -> Option<(&'static str, &'static str)> {
    let Type::Struct(name, _) = ty else { return None };
    if layouts.has_struct(name) {
        return None;
    }
    match name.as_str() {
        "Sender" => Some(("paco_rt_sender_retain", "paco_rt_sender_release")),
        "Receiver" => Some(("paco_rt_receiver_retain", "paco_rt_receiver_release")),
        "JoinHandle" => Some(("paco_rt_join_handle_retain", "paco_rt_join_handle_release")),
        "TcpListener" => Some(("paco_rt_tcp_listener_retain", "paco_rt_tcp_listener_release")),
        "TcpStream" => Some(("paco_rt_tcp_stream_retain", "paco_rt_tcp_stream_release")),
        _ => None,
    }
}

/// The byte size of one `[]T` element (or boxed value) of type `elem`.
pub fn element_size(elem: &Type, layouts: &TypeLayouts<'_>) -> u64 {
    match elem {
        Type::Struct(name, args) if layouts.has_struct(name) => layouts.struct_layout(name, args).size,
        Type::Struct(..) => 8,
        Type::Enum(name, args) => layouts.enum_layout(name, args).size,
        Type::Tuple(items) => layouts.tuple_layout(items).size,
        Type::Array(_) => layouts.size_of(elem),
        _ => scalar_layout(elem).map_or(8, |layout| layout.size),
    }
}

/// How many locals that may need a drop a function can have before a backend
/// keeps their ownership in memory instead of registers.
///
/// Every call that can unwind jumps to the block that runs the drops a frame
/// owes, and there each register takes one more input per call. A function
/// where each call yields another value to drop, like a run of
/// `let x = f()?;`, then costs the square of its length to compile. On such
/// runs, `--release` builds faster and smaller from memory above some 30
/// owners, and from registers below that.
pub const MAX_REGISTER_OWNERS: usize = 32;

/// Maps each type with a user `fn drop(&mut self)` to that function's symbol.
/// The keys are canonical (`TypeLayouts::canonical`): a type is `Item` in the
/// body of its `drop` and `a::Item` where another module holds one.
pub fn user_drop_fns<'b>(
    bodies: impl IntoIterator<Item = (&'b str, &'b Body)>,
    layouts: &TypeLayouts<'_>,
) -> HashMap<Type, String> {
    bodies
        .into_iter()
        .filter_map(|(name, body)| {
            let [LocalDecl { ty: Type::Borrow { mutable: true, ty }, .. }] = &body.locals[..body.param_count] else {
                return None;
            };
            let (Type::Struct(owner, args) | Type::Enum(owner, args)) = ty.as_ref() else { return None };
            let expected = mangled_name(&format!("{owner}::drop"), args);
            // A body name carries its module prefix (`root::Msg::drop`); the
            // type's own name in this body may be bare, so accept the
            // qualified form as the same method.
            ((name == expected || name.ends_with(&format!("::{expected}"))) && body.return_ty == Type::Unit)
                .then(|| (layouts.canonical(ty), name.to_string()))
        })
        .collect()
}

struct Analysis<'a, 'l, V> {
    layouts: &'a TypeLayouts<'l>,
    user_drops: &'a HashMap<Type, V>,
    memo: HashMap<Type, bool>,
    visiting: HashSet<Type>,
}

impl<V> Analysis<'_, '_, V> {
    fn needs_drop(&mut self, ty: &Type) -> bool {
        if let Some(known) = self.memo.get(ty) {
            return *known;
        }
        if !self.visiting.insert(ty.clone()) {
            return false;
        }
        let result = match ty {
            Type::String | Type::Slice(_) => true,
            // A closure owns a heap-allocated, reference-counted
            // environment and needs the usual drop/clone glue; a C
            // function pointer (`extern_abi` set) is a bare code address
            // with nothing to own — see `is_copy` in `lower.rs`, which
            // draws the same line.
            Type::Fn(_, _, extern_abi, ..) => extern_abi.is_none(),
            _ if is_cell(ty, self.layouts)
                || is_generator(ty, self.layouts)
                || handle_fns(ty, self.layouts).is_some() =>
            {
                true
            }
            _ if CellGuard::of(ty).is_some() || boxed(ty, self.layouts).is_some() || dyn_owner(ty).is_some() => true,
            _ if unresolved(ty) => false,
            Type::Struct(name, _) if !self.layouts.has_struct(name) => false,
            Type::Array(_) if arrays::elements(ty) == 0 => false,
            Type::Struct(..) | Type::Enum(..) | Type::Tuple(_) | Type::Array(_) => {
                self.user_drops.contains_key(&self.layouts.canonical(ty))
                    || children(ty, self.layouts).iter().any(|child| self.needs_drop(child))
            }
            _ => false,
        };
        self.visiting.remove(ty);
        self.memo.insert(ty.clone(), result);
        result
    }
}

pub fn unresolved(ty: &Type) -> bool {
    match ty {
        Type::Generic(_) | Type::Unknown | Type::Error => true,
        Type::Struct(_, args) | Type::Enum(_, args) | Type::Tuple(args) | Type::Array(args) => {
            args.iter().any(unresolved)
        }
        Type::Slice(inner) | Type::Borrow { ty: inner, .. } | Type::RawPointer { ty: inner, .. } => unresolved(inner),
        _ => false,
    }
}

pub fn children(ty: &Type, layouts: &TypeLayouts<'_>) -> Vec<Type> {
    match ty {
        Type::Slice(elem) => vec![elem.as_ref().clone()],
        Type::Struct(_, args) if is_cell(ty, layouts) => args.iter().take(1).cloned().collect(),
        _ if let Some(inner) = boxed(ty, layouts) => vec![inner.clone()],
        Type::Struct(name, args) if layouts.has_struct(name) => {
            layouts.struct_fields(name, args).into_iter().map(|(ty, _)| ty).collect()
        }
        Type::Enum(name, args) => layouts
            .enum_variants(name, args)
            .into_iter()
            .flat_map(|(_, fields)| fields.into_iter().map(|(ty, _)| ty))
            .collect(),
        Type::Tuple(items) => items.clone(),
        Type::Array(args) => vec![args[0].clone()],
        _ => Vec::new(),
    }
}

/// The type of each local and place of `body`, some more than once.
pub fn body_types(body: &Body, out: &mut Vec<Type>) {
    out.extend(body.locals.iter().map(|local| local.ty.clone()));
    for block in &body.blocks {
        for statement in &block.statements {
            match statement {
                Statement::Assign(place, rvalue) => {
                    place_types(place, out);
                    match rvalue {
                        Rvalue::Aggregate { ty, .. }
                        | Rvalue::Load { ty, .. }
                        | Rvalue::Vtable { ty, .. }
                        | Rvalue::DropGlue(ty) => out.push(ty.clone()),
                        Rvalue::Clone(place)
                        | Rvalue::Ref { place, .. }
                        | Rvalue::Discriminant(place)
                        | Rvalue::SliceLen(place)
                        | Rvalue::Subslice { place, .. } => place_types(place, out),
                        Rvalue::Use(Operand::Copy(place) | Operand::Move(place)) => place_types(place, out),
                        _ => {}
                    }
                }
                Statement::Store { ty, .. } => out.push(ty.clone()),
                Statement::Drop(place) => place_types(place, out),
                Statement::FreeBox { .. } | Statement::Forget(_) | Statement::StorageDead(_) => {}
            }
        }
    }
}

fn place_types(place: &Place, out: &mut Vec<Type>) {
    match place {
        Place::Local(_) => {}
        Place::Field { base, .. } | Place::VariantField { base, .. } | Place::Index { base, .. } => {
            place_types(base, out)
        }
        Place::Deref { ty, .. } => out.push(ty.clone()),
    }
}

/// Every type reachable from `bodies` that owns heap storage or runs a user
/// destructor, i.e. every type that needs drop and clone glue.
pub fn owning_types<'b, V>(
    bodies: impl IntoIterator<Item = &'b Body>,
    layouts: &TypeLayouts<'_>,
    user_drops: &HashMap<Type, V>,
) -> Vec<Type> {
    let mut analysis = Analysis { layouts, user_drops, memo: HashMap::new(), visiting: HashSet::new() };
    let mut types = reachable_types(bodies, layouts, &mut HashSet::new());
    types.retain(|ty| analysis.needs_drop(ty));
    types
}

/// Every concrete type the values of `bodies` hold or reach, less those
/// already in `seen`.
pub fn reachable_types<'b>(
    bodies: impl IntoIterator<Item = &'b Body>,
    layouts: &TypeLayouts<'_>,
    seen: &mut HashSet<Type>,
) -> Vec<Type> {
    let mut pending = vec![Type::String];
    for body in bodies {
        body_types(body, &mut pending);
    }
    let mut reached = Vec::new();
    while let Some(ty) = pending.pop() {
        if unresolved(&ty) || !seen.insert(ty.clone()) {
            continue;
        }
        pending.extend(next_types(&ty, layouts));
        reached.push(ty);
    }
    reached
}

/// The concrete types that a value of type `ty` holds or reaches, with `ty`.
pub fn types_from(ty: &Type, layouts: &TypeLayouts<'_>) -> Vec<Type> {
    let (mut seen, mut pending, mut reached) = (HashSet::new(), vec![ty.clone()], Vec::new());
    while let Some(ty) = pending.pop() {
        if unresolved(&ty) || !seen.insert(ty.clone()) {
            continue;
        }
        pending.extend(next_types(&ty, layouts));
        reached.push(ty);
    }
    reached
}

/// The types reached from a value of type `ty` in one step.
pub fn next_types(ty: &Type, layouts: &TypeLayouts<'_>) -> Vec<Type> {
    match ty {
        Type::Borrow { ty, .. } | Type::RawPointer { ty, .. } => vec![ty.as_ref().clone()],
        _ => children(ty, layouts),
    }
}

/// The fields glue visits for a struct or tuple, with their byte offsets.
pub fn glue_fields(ty: &Type, layouts: &TypeLayouts<'_>) -> Vec<(Type, u64)> {
    match ty {
        Type::Struct(..) if CellGuard::of(ty).is_some() => Vec::new(),
        Type::Struct(name, args) => layouts.struct_fields(name, args),
        Type::Tuple(items) => (0..items.len()).map(|index| layouts.tuple_field(items, index)).collect(),
        _ => Vec::new(),
    }
}
