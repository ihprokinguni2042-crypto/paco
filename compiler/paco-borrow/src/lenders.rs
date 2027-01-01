//! Which parameters a function's signature says its result may borrow from.
//! A caller keeps those arguments borrowed while it uses the result, and the
//! body can't return a borrow of any other.

use paco_types::{Lifetimes, Type};

use super::{
    BindingState, BorrowOrigin, Diagnostic, FnDecl, Owner, OwnerId, OwnershipState, Pat, Program, Reporter, Span, Ty,
    ast, expr_span, holds_mutable_borrow, is_open_or_holds, param_type, type_name,
};

/// For each parameter, whether the result may hold a borrow it was given.
///
/// A lifetime in the return type names the parameters that carry it. Without
/// one, what a method that borrows `self` returns follows `self` and the
/// parameters that carry the lifetime of `self`, and any other result follows
/// every parameter.
pub(super) fn lenders(
    params: &[Type],
    return_ty: &Type,
    lifetimes: &Lifetimes,
    is_method: bool,
    program: &Program,
) -> Vec<bool> {
    let mentions = |index: usize, names: &[String]| lifetimes.of_param(index).iter().any(|name| names.contains(name));
    if let Some(names) = lifetimes.returned()
        && borrows_in(return_ty, program) == Some(names.len())
    {
        return (0..params.len()).map(|index| mentions(index, names)).collect();
    }
    let follows_self = is_method && matches!(params.first(), Some(Type::Borrow { .. }));
    let self_lifetime = if follows_self { lifetimes.of_param(0) } else { &[] };
    let is_borrow = matches!(return_ty, Type::Borrow { .. });
    params
        .iter()
        .enumerate()
        .map(|(index, param)| match param {
            // `find(|x| x.done)` returns nothing that its callback holds.
            Type::Fn(_, given, ..)
                if !is_open_or_holds(given, program)
                    && !program.typed.task_types().reaches(return_ty, &|ty| matches!(ty, Type::Fn(..))) =>
            {
                false
            }
            _ if !follows_self || index == 0 || mentions(index, self_lifetime) => true,
            // `fn or(&self, other: &T) -> T` returns what a `T` holds.
            Type::Borrow { ty, .. } => !is_borrow && owned_parameter(return_ty, ty, program),
            _ => !is_borrow,
        })
        .collect()
}

/// How many borrows a `ty` holds, when its name shows each. `Self` can show
/// more than the signature writes.
fn borrows_in(ty: &Type, program: &Program) -> Option<usize> {
    let all = |items: &[Type]| items.iter().map(|item| borrows_in(item, program)).sum();
    match ty {
        Type::Borrow { .. } => Some(1),
        Type::Struct(name, args) | Type::Enum(name, args) if !holds_by_itself(name, program) => all(args),
        Type::Tuple(items) => all(items),
        Type::Slice(item) => borrows_in(item, program),
        _ => (!is_open_or_holds(ty, program)).then_some(0),
    }
}

/// Whether a value of the type `name` holds a borrow whatever its arguments are.
fn holds_by_itself(name: &str, program: &Program) -> bool {
    program.type_holds(&Type::Struct(name.to_string(), Vec::new()))
}

/// Whether `ty` spells a borrow, which can take a lifetime.
fn spells_borrow(ty: &Ty) -> bool {
    match ty {
        Ty::Borrow { .. } => true,
        Ty::Generic { args, .. } => args.iter().any(spells_borrow),
        Ty::Tuple(items, _) | Ty::Array(items, _) => items.iter().any(spells_borrow),
        Ty::Slice(item, _) => spells_borrow(item),
        _ => false,
    }
}

/// Whether `return_ty` holds, and not behind a borrow, a type parameter or a
/// type with a borrow that `param` names too.
fn owned_parameter(return_ty: &Type, param: &Type, program: &Program) -> bool {
    match return_ty {
        Type::Generic(_) => names(param, return_ty),
        Type::Struct(name, args) | Type::Enum(name, args) => {
            holds_by_itself(name, program) && names(param, return_ty)
                || args.iter().any(|arg| owned_parameter(arg, param, program))
        }
        Type::Tuple(items) => items.iter().any(|item| owned_parameter(item, param, program)),
        Type::Slice(item) => owned_parameter(item, param, program),
        _ => false,
    }
}

fn names(ty: &Type, parameter: &Type) -> bool {
    ty == parameter
        || match ty {
            Type::Struct(_, args) | Type::Enum(_, args) | Type::Tuple(args) => {
                args.iter().any(|arg| names(arg, parameter))
            }
            Type::Slice(ty) | Type::Borrow { ty, .. } => names(ty, parameter),
            _ => false,
        }
}

/// The parameters a function being checked can't return a borrow of.
#[derive(Clone, Debug, Default)]
pub(super) struct Withheld {
    params: Vec<(OwnerId, String)>,
    /// What the signature says the result borrows, for the diagnostic.
    lends: String,
    /// The result is a type such as `SplitIter`, which holds a borrow and has
    /// no place for a lifetime.
    unnamed: bool,
}

impl Withheld {
    pub(super) fn of(function: &FnDecl, program: &Program) -> Self {
        let Some(written) = function.return_ty.as_ref().filter(|_| !function.is_iter) else { return Self::default() };
        let Some(lenders) = own_lenders(function, program) else { return Self::default() };
        let name = |pattern: &Pat| match pattern {
            Pat::Ident(name, _) => Some(name.clone()),
            _ => None,
        };
        let mut lends = Vec::new();
        let mut params = Vec::new();
        for (param, lent) in function.params.iter().zip(lenders) {
            let (Some(name), Some(id)) = (name(&param.pattern), program.locals.pat(&param.pattern)) else { continue };
            if lent {
                lends.push(format!("`{name}`"));
            } else {
                params.push((OwnerId::Local(id), name));
            }
        }
        Self { params, lends: lends.join(" and "), unnamed: !spells_borrow(written) }
    }

    fn holds(&self, id: OwnerId) -> bool {
        self.params.iter().any(|(param, _)| *param == id)
    }
}

/// The `lenders` of `function`, if its result may hold a borrow.
fn own_lenders(function: &FnDecl, program: &Program) -> Option<Vec<bool>> {
    let return_ty = program.typed.type_of_fn_return(function).filter(|ty| is_open_or_holds(ty, program))?;
    let params: Option<Vec<Type>> = function.params.iter().map(|param| param_type(param, program)).collect();
    let lifetimes = Lifetimes::of(&function.params, function.return_ty.as_ref());
    Some(lenders(&params?, return_ty, &lifetimes, has_self(function), program))
}

impl Owner {
    /// What the parameter `name` was given, which outlives the call.
    fn given(name: &str) -> Self {
        Self::local(None, name.to_string())
    }

    /// Whether this is what a parameter was given, and not a local.
    pub(super) fn is_given(&self) -> bool {
        self.id.is_none() && !self.is_temporary() && !self.is_env()
    }
}

/// Reports a method of `methods T: Trait` whose result borrows a parameter that
/// the trait doesn't say it does: a caller that knows only the trait would let
/// go of that argument too soon.
pub(super) fn check_trait_method(method: &FnDecl, trait_ref: &Ty, program: &Program, reporter: &mut Reporter) {
    let Some(trait_name) = type_name(trait_ref) else { return };
    let name = ast::base_method_name(&method.name);
    let Some(declared) = program.typed.trait_method(&trait_name, name).filter(|_| !method.is_iter) else { return };
    let Some(own) = own_lenders(method, program) else { return };
    let declared =
        lenders(&declared.all_params(), declared.return_ty(), declared.lifetimes(), has_self(method), program);
    let extra = method.params.iter().zip(own.iter().zip(&declared)).find(|(_, (own, declared))| **own && !**declared);
    let Some((param, _)) = extra else { return };
    let Pat::Ident(param_name, _) = &param.pattern else { return };
    reporter.push(
        Diagnostic::error(
            "PACO-E0603",
            param.span,
            format!("the result of `{name}` borrows `{param_name}`, and `{trait_name}` doesn't say so"),
        )
        .with_note("write the lifetimes that the trait's own declaration has"),
    );
}

pub(super) fn has_self(function: &FnDecl) -> bool {
    function.params.first().is_some_and(|param| matches!(&param.pattern, Pat::Ident(name, _) if name == "self"))
}

/// The origin of a parameter that can't be returned, read as a value. Any other
/// parameter has none: what it borrows is not a local here.
pub(super) fn given_origin(
    binding: &BindingState,
    read_at: Span,
    program: &Program,
    state: &OwnershipState,
) -> Option<BorrowOrigin> {
    if !binding.borrows.is_empty() || !state.withheld.holds(binding.id) {
        return None;
    }
    Some(BorrowOrigin {
        owner: Owner::given(&binding.name),
        mutable: binding.ty.as_ref().is_some_and(|ty| holds_mutable_borrow(ty, program)),
        created_at: read_at,
        local_escape: false,
        field_path: None,
    })
}

/// Reports a returned borrow of a parameter that the signature doesn't name.
pub(super) fn check_returned(
    origins: &[BorrowOrigin],
    value: &super::Expr,
    state: &OwnershipState,
    reporter: &mut Reporter,
) {
    let withheld = &state.withheld;
    let returned = withheld.params.iter().find(|(id, name)| {
        origins.iter().any(|origin| origin.owner.id == Some(*id) || origin.owner == Owner::given(name))
    });
    let Some((_, name)) = returned else { return };
    let lends = if withheld.lends.is_empty() { "no parameter" } else { &withheld.lends };
    reporter.push(
        Diagnostic::error(
            "PACO-E0603",
            expr_span(value),
            format!("this returns a borrow of `{name}`, and the signature says the result borrows {lends}"),
        )
        .with_note(if withheld.unnamed && name != "self" {
            format!("write the same lifetime, such as `'a`, on the type of `{name}` and on `self`")
        } else {
            format!("write the same lifetime, such as `'a`, on the type of `{name}` and on the return type")
        }),
    );
}
