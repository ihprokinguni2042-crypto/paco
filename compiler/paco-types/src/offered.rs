//! What may follow `value.` and `Type::` where an editor asks, found by the
//! same tables a call is checked with.

use std::collections::BTreeMap;

use paco_syntax::ast::base_method_name;

use super::{
    FunctionContext, FunctionSig, Program, Type, field_is_visible, instantiated_struct_fields, satisfies,
    target_type_name,
};
use paco_diag::Reporter;

/// The name an editor puts where its cursor is, so that the text around it is
/// a program: `value.`, then this.
pub const CURSOR: &str = "__cursor__";

/// A field, method or function that may be written where [`CURSOR`] is.
#[derive(Clone, Debug)]
pub struct Offered {
    pub name: String,
    /// The type or trait that has it, as the program names it.
    pub owner: String,
    pub is_field: bool,
    pub signature: String,
}

impl Program {
    /// A function is checked more than once, and the first time without all
    /// that is known about its variables.
    pub(super) fn offer(&self, found: Vec<Offered>) {
        if !found.is_empty() {
            self.offered.replace(found);
        }
    }
}

/// The fields and methods of a value of type `ty`, or of `inner`, what a call
/// sees through it.
pub(super) fn of_value(ty: &Type, inner: &Type, program: &Program, context: &FunctionContext<'_>) -> Vec<Offered> {
    // By name, and the first one found is the one a call would choose.
    let mut found: BTreeMap<String, Offered> = BTreeMap::new();
    for ty in [ty, inner] {
        let mut ty = ty;
        while let Type::Borrow { ty: inner, .. } = ty {
            ty = inner;
        }
        fields(ty, program, &mut found);
        methods(ty, program, context, &mut found);
    }
    found.into_values().collect()
}

fn fields(ty: &Type, program: &Program, found: &mut BTreeMap<String, Offered>) {
    let Type::Struct(owner, _) = ty else { return };
    let fields = instantiated_struct_fields(ty, program, &mut Reporter::new()).unwrap_or_default();
    for (name, field) in fields.into_iter().filter(|(name, _)| field_is_visible(program, owner, name)) {
        let signature = format!("{name}: {}", field.name());
        found.entry(name.clone()).or_insert(Offered { name, owner: owner.clone(), is_field: true, signature });
    }
}

fn methods(ty: &Type, program: &Program, context: &FunctionContext<'_>, found: &mut BTreeMap<String, Offered>) {
    let mut offer = |owner: &str, name: &str, signature: String| {
        let (name, owner) = (base_method_name(name).to_string(), owner.to_string());
        found.entry(name.clone()).or_insert(Offered { name, owner, is_field: false, signature });
    };
    if let Some(own) = target_type_name(ty) {
        for ((owner, name), signature) in &program.methods {
            if *owner == own {
                offer(owner, name, text(name, signature));
            }
        }
    }
    if matches!(ty, Type::Slice(_)) {
        offer("[]", "len", "fn len(&self) -> i64".to_string());
    }
    let traits = match ty {
        Type::Generic(name) => context.bounds.get(name).into_iter().flatten().map(|bound| bound.id.clone()).collect(),
        Type::Dyn(name) => program.traits.get(name).map(|info| info.id.clone()).into_iter().collect(),
        _ => Vec::new(),
    };
    for id in traits {
        let Some(info) = program.trait_infos.get(&id) else { continue };
        for (name, signature) in info.method_sigs.iter().filter(|(_, signature)| signature.receiver.is_some()) {
            offer(&id, name, text(name, signature));
        }
    }
    for info in &program.defaults {
        for (name, key) in info.methods() {
            let owner = super::traits::default_owner(&info.trait_id);
            let Some(signature) = program.methods.get(&(owner, key.clone())) else { continue };
            if !program.inherited(ty, name, true, context, &mut Vec::new).is_empty() {
                offer(&info.trait_id, name, text(name, signature));
            }
        }
    }
    if satisfies(ty, "Clone", program, Some(context)) {
        offer("Clone", "clone", "fn clone(&self) -> Self".to_string());
    }
}

/// The functions a type has without a value: `Vec::new`.
pub(super) fn of_type(ty: &Type, program: &Program) -> Vec<Offered> {
    let Some(own) = target_type_name(ty) else { return Vec::new() };
    let functions = program.associated.iter().filter(|((owner, _), _)| *owner == own);
    let mut found: Vec<Offered> = functions
        .map(|((owner, name), signature)| Offered {
            name: base_method_name(name).to_string(),
            owner: owner.clone(),
            is_field: false,
            signature: text(name, signature),
        })
        .collect();
    found.sort_by(|left, right| left.name.cmp(&right.name));
    found
}

fn text(name: &str, signature: &FunctionSig) -> String {
    let receiver = signature.receiver.as_ref().map(|receiver| match (receiver.by_value, receiver.mutable) {
        (true, _) => "self".to_string(),
        (false, true) => "&mut self".to_string(),
        (false, false) => "&self".to_string(),
    });
    let params = signature.params.iter().enumerate().map(|(at, ty)| match signature.written.names.get(at) {
        Some(name) => format!("{name}: {}", ty.name()),
        None => ty.name(),
    });
    let params: Vec<String> = receiver.into_iter().chain(params).collect();
    let returns = match &signature.return_ty {
        Type::Unit => String::new(),
        ty => format!(" -> {}", ty.name()),
    };
    format!("fn {}({}){returns}", base_method_name(name), params.join(", "))
}
