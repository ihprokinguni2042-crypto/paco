//! The methods a trait gives a body, as code every satisfying type shares.

use crate::ast::{FnDecl, FnSignature, GenericParam, GenericParamKind, Item, MethodsBlock, Module, TraitDecl, Ty};

/// Adds to `module` a block for each trait with default methods,
/// `methods<Self: Trait> Self: Trait { .. }`: one generic function per method,
/// checked and lowered once like any other, with the type that inherits it
/// as its parameter `Self`.
pub fn add_default_blocks(module: &mut Module) {
    let blocks: Vec<Item> = module
        .items
        .iter()
        .filter_map(|item| match item {
            Item::Trait(decl) => default_block(decl).map(Item::Methods),
            _ => None,
        })
        .collect();
    module.items.extend(blocks);
}

/// Whether `block` holds a trait's default methods. The name `Self` is
/// reserved, so no block in the source has this target.
pub fn is_default_block(block: &MethodsBlock) -> bool {
    matches!(&block.target, Ty::Path(path, _) if path == &["Self"])
}

fn default_block(decl: &TraitDecl) -> Option<MethodsBlock> {
    let methods: Vec<FnDecl> = decl.methods.iter().filter_map(|method| default_method(decl, method)).collect();
    if methods.is_empty() {
        return None;
    }
    let path = vec![decl.name.clone()];
    let args: Vec<Ty> = decl
        .generics
        .iter()
        .filter(|param| param.takes_argument())
        .map(|param| Ty::Path(vec![param.name.clone()], param.span))
        .collect();
    let trait_ref =
        if args.is_empty() { Ty::Path(path, decl.span) } else { Ty::Generic { path, args, span: decl.span } };
    let this = GenericParam {
        name: "Self".to_string(),
        kind: GenericParamKind::Type,
        bounds: vec![trait_ref.clone()],
        span: decl.span,
    };
    let mut block = MethodsBlock {
        generics: std::iter::once(this).chain(decl.generics.iter().cloned()).collect(),
        target: Ty::Path(vec!["Self".to_string()], decl.span),
        trait_ref: Some(trait_ref),
        methods,
        consts: Vec::new(),
        assoc_types: Vec::new(),
        attrs: Vec::new(),
        span: decl.span,
    };
    block.qualify_methods();
    Some(block)
}

fn default_method(decl: &TraitDecl, method: &FnSignature) -> Option<FnDecl> {
    Some(FnDecl {
        name: method.name.clone(),
        name_splice: None,
        generics: method.generics.clone(),
        params: method.params.clone(),
        return_ty: method.return_ty.clone(),
        body: method.body.clone()?,
        is_pub: decl.is_pub,
        is_unsafe: false,
        is_iter: false,
        is_comptime: false,
        is_unread: false,
        extern_abi: None,
        attrs: method.attrs.clone(),
        span: method.span,
    })
}
