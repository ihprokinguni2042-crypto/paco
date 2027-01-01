//! The types a module's declarations write, for the comparison with the
//! compiler written in Paco (#551).

use std::collections::{HashMap, HashSet};

use paco_diag::Reporter;
use paco_span::Span;
use paco_syntax::ast::{
    self, AssocTypeDecl, ConstDecl, FieldDecl, FnDecl, GenericParam, Item, MethodsBlock, Module, Param, Ty,
};
use paco_syntax::defaults::is_default_block;

use super::{
    BOX, Bound, ImplInfo, Program, TraitId, Type, VariantFields, declared_types, generic_substitutions, named,
    nominal_self_type, ty_span,
};

/// Something a declaration writes, with its names resolved.
pub enum Written {
    Type(Type),
    /// `param: Trait<args, Name = Type>`.
    Bound {
        param: String,
        trait_id: TraitId,
        args: Vec<Type>,
        assoc: Vec<(String, Type)>,
    },
    /// `methods target: Trait<args> { type Name = Type; .. }`, which overlaps
    /// no block before it. `wanted` has the signature that the trait asks of
    /// each method the block defines, `fn(&self) -> i64`.
    Impl {
        target: Type,
        trait_id: TraitId,
        args: Vec<Type>,
        assoc: Vec<(String, Type)>,
        wanted: Vec<(String, String)>,
    },
}

/// Every type and every bound that the declarations of `module` write, outside
/// function bodies, with what it stands for. A bound comes after the types of
/// its declaration's fields or signature, at the place of its parameter. The
/// blocks that make a type satisfy a trait come last.
pub fn written_types(module: &Module, imports: &[(String, &Module)], reporter: &mut Reporter) -> Vec<(Span, Written)> {
    let mut program = Program::of_shapes(module, imports);
    let mut walk = Walk { program: &program, reporter, written: Vec::new() };
    for item in &module.items {
        walk.item(item);
    }
    let mut written = walk.written;
    let mut own = Vec::new();
    for block in trait_blocks(module) {
        let Some(info) = program.impl_header(block, true, reporter) else { continue };
        // The walk reported the errors in the signatures.
        program.collect_impl_methods(block, &info, &mut Reporter::new());
        if program.check_impl_home(&info, reporter) {
            own.push((block, info.clone()));
        }
        program.impls.push(info);
    }
    for (block, info) in own {
        program.check_impl_members(block, &info, reporter);
        let wanted = program.wanted_texts(block, &info);
        let ImplInfo { target, trait_id, args, assoc, span, .. } = info;
        written.push((span, Written::Impl { target, trait_id, args, assoc, wanted }));
    }
    written
}

/// The `methods T: Trait` blocks that `module` writes.
fn trait_blocks(module: &Module) -> impl Iterator<Item = &MethodsBlock> {
    module.items.iter().filter_map(|item| match item {
        Item::Methods(block) if block.trait_ref.is_some() && !is_default_block(block) => Some(block),
        _ => None,
    })
}

impl Program {
    /// The first steps of `from_module_with_imports`: which types and traits
    /// have which names, and which imported types satisfy which traits.
    fn of_shapes(module: &Module, imports: &[(String, &Module)]) -> Self {
        let mut program = Self::default();
        program.register_prelude();
        program.own_types = declared_types(module).into_keys().map(str::to_string).collect();
        if !program.own_types.contains(BOX) {
            program.register_box();
        }
        program.collect_trait_heads(module, imports);
        let mut imported_shapes = HashSet::new();
        for (qualifier, imported) in imports {
            program.import_type_shapes(imported, qualifier, &mut imported_shapes);
        }
        program.import_traits(imports);
        for block in imports.iter().flat_map(|(_, imported)| trait_blocks(imported)) {
            program.collect_impl(block, false, &mut Reporter::new());
        }
        program.collect_types(module, &imported_shapes, &mut Reporter::new());
        program.collect_traits(module, &mut Reporter::new());
        program
    }
}

struct Walk<'a> {
    program: &'a Program,
    reporter: &'a mut Reporter,
    written: Vec<(Span, Written)>,
}

impl Walk<'_> {
    fn ty(&mut self, ty: &Ty, env: &HashMap<String, Type>) -> Type {
        let resolved = self.program.ty_from_ast(ty, env, self.reporter);
        self.written.push((ty_span(ty), Written::Type(resolved.clone())));
        resolved
    }

    /// Lists and checks the bounds of `params`, some of those `env` has.
    fn bounds(&mut self, params: &[GenericParam], env: &HashMap<String, Type>) {
        self.program.check_bounds_declared(params.iter().map(|param| &param.bounds), env, self.reporter);
        for param in params {
            for (param_name, bounds) in self.program.resolve_bounds([param], env) {
                for Bound { id, args, assoc } in bounds {
                    let bound = Written::Bound { param: param_name.clone(), trait_id: id, args, assoc };
                    self.written.push((param.span, bound));
                }
            }
        }
    }

    fn item(&mut self, item: &Item) {
        match item {
            Item::Fn(function) => self.function(function, &[], &HashMap::new()),
            Item::Struct(decl) => {
                let env = self.program.params_env(&decl.generics);
                self.fields(&decl.fields, &env);
                let self_ty = nominal_self_type(&decl.name, &decl.generics, false);
                self.header_bounds(&decl.generics, env, self_ty.clone(), &decl.assoc_types);
                self.members(self_ty, &decl.generics, &decl.assoc_types, &decl.consts, &decl.methods);
            }
            Item::Enum(decl) => {
                let env = self.program.params_env(&decl.generics);
                for variant in &decl.variants {
                    match &variant.fields {
                        VariantFields::Unit => {}
                        VariantFields::Tuple(types) => types.iter().for_each(|ty| drop(self.ty(ty, &env))),
                        VariantFields::Struct(fields) => self.fields(fields, &env),
                    }
                }
                let self_ty = nominal_self_type(&decl.name, &decl.generics, true);
                self.header_bounds(&decl.generics, env, self_ty.clone(), &decl.assoc_types);
                self.members(self_ty, &decl.generics, &decl.assoc_types, &decl.consts, &decl.methods);
            }
            Item::Methods(block) => {
                let env = self.program.params_env(&block.generics);
                let target = self.ty(&block.target, &env);
                self.header_bounds(&block.generics, env, target.clone(), &block.assoc_types);
                self.members(target, &block.generics, &block.assoc_types, &block.consts, &block.methods);
            }
            Item::Trait(decl) => {
                let env = self.program.trait_env(decl);
                for assoc in &decl.assoc_types {
                    if let Some(default) = &assoc.default {
                        self.ty(default, &env);
                    }
                    self.program.check_bounds_declared([&assoc.bounds], &env, self.reporter);
                }
                self.bounds(&decl.generics, &env);
                for method in &decl.methods {
                    self.signature(&method.params, method.return_ty.as_ref(), &decl.generics, &method.generics, &env);
                }
            }
            Item::Const(decl) => drop(self.ty(&decl.ty, &HashMap::new())),
            Item::Extern(block) => {
                for function in &block.functions {
                    let generics = &function.generics;
                    self.signature(&function.params, function.return_ty.as_ref(), &[], generics, &HashMap::new());
                }
            }
            Item::Use(_) => {}
        }
    }

    fn fields(&mut self, fields: &[FieldDecl], env: &HashMap<String, Type>) {
        for field in fields {
            self.ty(&field.ty, env);
        }
    }

    /// The bounds of a header, which may name `Self` and what it declares.
    fn header_bounds(
        &mut self,
        generics: &[GenericParam],
        mut env: HashMap<String, Type>,
        self_ty: Type,
        assoc_types: &[AssocTypeDecl],
    ) {
        self.program.declare_self(&mut env, generics, self_ty, assoc_types);
        self.bounds(generics, &env);
    }

    /// What a struct, an enum or a `methods` block has inside, with `Self`
    /// and the associated types it declares in scope.
    fn members(
        &mut self,
        self_ty: Type,
        generics: &[GenericParam],
        assoc_types: &[AssocTypeDecl],
        consts: &[ConstDecl],
        methods: &[FnDecl],
    ) {
        let env = self.program.self_env(generics, self_ty, assoc_types);
        for assoc in assoc_types {
            if let Some(ty) = &assoc.default {
                self.ty(ty, &env);
            }
        }
        for decl in consts {
            self.ty(&decl.ty, &HashMap::new());
        }
        for method in methods {
            self.function(method, generics, &env);
        }
    }

    fn function(&mut self, function: &FnDecl, owner: &[GenericParam], env: &HashMap<String, Type>) {
        self.signature(&function.params, function.return_ty.as_ref(), owner, &function.generics, env);
    }

    fn signature(
        &mut self,
        params: &[Param],
        return_ty: Option<&Ty>,
        owner: &[GenericParam],
        generics: &[GenericParam],
        env: &HashMap<String, Type>,
    ) {
        let mut env = env.clone();
        env.extend(generic_substitutions(&ast::generic_names(generics)));
        self.program.declare_projections(owner.iter().chain(generics), &mut env);
        let previous = named::set_rigid(named::dim_param_names(owner.iter().chain(generics)));
        for ty in params.iter().map(|param| &param.ty).chain(return_ty) {
            self.ty(ty, &env);
        }
        self.bounds(generics, &env);
        named::set_rigid(previous);
    }
}
