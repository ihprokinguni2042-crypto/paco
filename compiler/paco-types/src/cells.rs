//! `Rc`, `Arc` and the cells (spec §3, "Escape hatch: reference counting"):
//! their methods, what a cell may hold, and using a value through an `Rc`.

use paco_diag::Diagnostic;
use paco_span::Span;
use paco_syntax::ast::{self, Expr};

use super::traits::Bound;
use super::{FunctionSig, IntWidth, Program, Receiver, Type, dyn_owner};

/// The value behind the outermost `count` pointers (`Rc`, `Arc`, or a `Box` in
/// one) of `ty`, each of which may be borrowed.
pub fn see_through(ty: &Type, count: usize) -> &Type {
    match ty {
        Type::Borrow { ty, .. } if count > 0 => see_through(ty, count),
        Type::Struct(_, args) if count > 0 => see_through(&args[0], count - 1),
        _ => ty,
    }
}

/// The type of a method's receiver without the borrow around it, and that
/// borrow's mutability. An `Rc` or `Arc` that has no such method itself stands
/// for a `&` of the value it holds.
pub(crate) fn method_receiver(receiver: &Expr, ty: Type, method: &str, program: &Program) -> (Type, Option<bool>) {
    let count = if method == ast::FOR_ITER_METHOD {
        0
    } else {
        shared_layers(&ty, program, |ty| program.has_member(ty, method))
    };
    let receiver_ty = note_seen_through(receiver, ty, count, program);
    let (ty, borrow) = match crate::single_borrow(receiver_ty) {
        Type::Borrow { mutable, ty } => (*ty, Some(mutable)),
        other => (other, None),
    };
    if count == 0 {
        return (ty, borrow);
    }
    program.receivers.borrow_mut().insert(receiver, false);
    (ty, Some(false))
}

/// The struct a field is read from: `ty` without the borrow and the `Rc`s
/// around it.
pub(crate) fn field_base(base: &Expr, ty: Type, program: &Program) -> Type {
    let count = shared_layers(&ty, program, |_| false);
    match crate::single_borrow(note_seen_through(base, ty, count, program)) {
        Type::Borrow { ty, .. } => *ty,
        ty => ty,
    }
}

fn note_seen_through(expr: &Expr, ty: Type, count: usize, program: &Program) -> Type {
    if count == 0 {
        return ty;
    }
    program.seen_through.borrow_mut().insert(expr, count);
    see_through(&ty, count).clone()
}

/// How many `Rc`s and `Arc`s to look through in `ty`, with each `Box` inside
/// one, to reach a type that is none of them, or one that is `enough`. A
/// pointer to a `dyn Trait` is not looked through: it is what has the vtable.
fn shared_layers(ty: &Type, program: &Program, enough: impl Fn(&Type) -> bool) -> usize {
    let mut layers = 0;
    let mut ty = ty;
    loop {
        ty = match ty {
            Type::Borrow { ty, .. } => ty,
            _ if dyn_owner(ty).is_some() => return layers,
            Type::Struct(name, args)
                if matches!(name.as_str(), "Rc" | "Arc") && program.is_prelude(name)
                    || layers > 0 && program.boxed(ty).is_some() =>
            {
                if enough(ty) {
                    return layers;
                }
                layers += 1;
                &args[0]
            }
            _ => return layers,
        };
    }
}

fn generic(name: &str) -> Type {
    Type::Generic(name.to_string())
}

fn borrow(mutable: bool, ty: Type) -> Type {
    Type::Borrow { mutable, ty: Box::new(ty) }
}

impl Program {
    /// Whether `name` means the compiler's own type here.
    fn is_prelude(&self, name: &str) -> bool {
        self.prelude_types.contains(name) && !self.own_structs.contains(name)
    }

    /// What `ty`, an `Rc` or `Arc` of a type with a size, holds.
    pub(crate) fn counted<'t>(&self, ty: &'t Type) -> Option<&'t Type> {
        match ty {
            Type::Struct(name, args) if matches!(name.as_str(), "Rc" | "Arc") && self.is_prelude(name) => {
                args.first().filter(|inner| !matches!(inner, Type::Dyn(_)))
            }
            _ => None,
        }
    }

    pub(crate) fn register_shared_cells(&mut self) {
        for name in ["Rc", "Arc", "Cell", "RefCell", "Mutex", "RwLock"] {
            let new = FunctionSig {
                written: crate::Spelling::default(),
                generics: vec!["T".to_string()],
                params: vec![generic("T")],
                body_params: vec![generic("T")],
                return_ty: Type::Struct(name.to_string(), vec![generic("T")]),
                receiver: None,
                requires_unsafe: false,
                requires_comptime: false,
                extern_abi: None,
            };
            self.associated.insert((name.to_string(), "new".to_string()), new);
        }
        for name in ["Rc", "Arc"] {
            self.register_cell_method(name, "get", &[], Vec::new(), borrow(false, generic("T")));
            self.register_cell_method(
                name,
                "clone",
                &[],
                Vec::new(),
                Type::Struct(name.to_string(), vec![generic("T")]),
            );
            self.register_cell_method(name, "strong_count", &[], Vec::new(), Type::Int(IntWidth::I64));
        }
        self.register_cell_method("Cell", "get", &[], Vec::new(), generic("T"));
        let copy = || vec![("T".to_string(), vec![Bound::plain("Copy")])];
        self.type_bounds.insert("Cell".to_string(), copy());
        self.bounds.insert("Cell::new".to_string(), copy());
        for name in ["RefCell", "Mutex", "RwLock"] {
            for (method, mutable) in [("read", false), ("update", true)] {
                let f = Type::Fn(vec![borrow(mutable, generic("T"))], Box::new(generic("R")), None, false, false);
                self.register_cell_method(name, method, &["R"], vec![f], generic("R"));
            }
        }
        for name in ["Mutex", "RwLock"] {
            self.register_cell_method(name, "is_poisoned", &[], Vec::new(), Type::Bool);
        }
        for name in ["Cell", "RefCell", "Mutex", "RwLock"] {
            self.register_cell_method(name, "set", &[], vec![generic("T")], Type::Unit);
            self.register_cell_method(name, "replace", &[], vec![generic("T")], generic("T"));
        }
    }

    fn register_cell_method(&mut self, owner: &str, name: &str, generics: &[&str], params: Vec<Type>, return_ty: Type) {
        let mut body_params = vec![Type::Struct(owner.to_string(), vec![generic("T")])];
        body_params.extend(params.iter().cloned());
        self.methods.insert(
            (owner.to_string(), name.to_string()),
            FunctionSig {
                written: crate::Spelling::default(),
                generics: generics.iter().map(|name| (*name).to_string()).collect(),
                params,
                body_params,
                return_ty,
                receiver: Some(Receiver { mutable: false, by_value: false }),
                requires_unsafe: false,
                requires_comptime: false,
                extern_abi: None,
            },
        );
    }

    /// The error for a type written `name<args>` whose value is changed
    /// through a `&self`, when what it holds may be a borrow.
    pub(crate) fn cell_content_error(&self, name: &str, args: &[Type], span: Span) -> Option<Diagnostic> {
        let [content] = args else { return None };
        (is_mutable_cell(name) && self.is_prelude(name) && self.task_types.holds_borrow_or_fn(content))
            .then(|| cell_holds_borrow(name, content, span))
    }
}

/// Whether the prelude's `name` changes its value through a `&self`, where the
/// borrow checker sees no store.
pub fn is_mutable_cell(name: &str) -> bool {
    matches!(name, "Cell" | "RefCell" | "Mutex" | "RwLock")
}

pub fn cell_holds_borrow(cell: &str, content: &Type, span: Span) -> Diagnostic {
    let message = format!("a `{cell}` cannot hold `{}`: a borrow put into it could outlive its owner", content.name());
    Diagnostic::error("PACO-E0602", span, message)
        .with_note("hold an owned value: a `clone()`, an `Rc` or `Arc`, or a `move fn(..)`")
}
