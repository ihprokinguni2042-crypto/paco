//! The types a module's declarations write, for the comparison with the
//! compiler written in Paco (#551).

use std::collections::{HashMap, HashSet};

use paco_diag::Reporter;
use paco_span::Span;
use paco_syntax::ast::{self, AssocTypeDecl, ConstDecl, FieldDecl, FnDecl, GenericParam, Item, Module, Param, Ty};

use super::{
    BOX, Program, Type, VariantFields, declared_types, generic_substitutions, named, nominal_self_type, ty_span,
};

/// Every type that the declarations of `module` write, outside function
/// bodies, with what it stands for. Bounds are neither listed nor used:
/// `T::Item` stays as it is even where a bound of `T` fixes it.
pub fn written_types(module: &Module, imports: &[(String, &Module)], reporter: &mut Reporter) -> Vec<(Span, Type)> {
    let program = Program::of_shapes(module, imports);
    let mut written = Written { program: &program, reporter, types: Vec::new() };
    for item in &module.items {
        written.item(item);
    }
    written.types
}

impl Program {
    /// The first steps of `from_module_with_imports`: which types and traits
    /// have which names, and nothing about what they can do.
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
        program.collect_types(module, &imported_shapes, &mut Reporter::new());
        program.collect_traits(module, &mut Reporter::new());
        program
    }
}

struct Written<'a> {
    program: &'a Program,
    reporter: &'a mut Reporter,
    types: Vec<(Span, Type)>,
}

impl Written<'_> {
    fn ty(&mut self, ty: &Ty, env: &HashMap<String, Type>) -> Type {
        let resolved = self.program.ty_from_ast(ty, env, self.reporter);
        self.types.push((ty_span(ty), resolved.clone()));
        resolved
    }

    fn item(&mut self, item: &Item) {
        match item {
            Item::Fn(function) => self.function(function, &[], &HashMap::new()),
            Item::Struct(decl) => {
                let env = generic_substitutions(&ast::generic_names(&decl.generics));
                self.fields(&decl.fields, &env);
                let self_ty = nominal_self_type(&decl.name, &decl.generics, false);
                self.members(self_ty, &decl.generics, &decl.assoc_types, &decl.consts, &decl.methods);
            }
            Item::Enum(decl) => {
                let env = generic_substitutions(&ast::generic_names(&decl.generics));
                for variant in &decl.variants {
                    match &variant.fields {
                        VariantFields::Unit => {}
                        VariantFields::Tuple(types) => types.iter().for_each(|ty| drop(self.ty(ty, &env))),
                        VariantFields::Struct(fields) => self.fields(fields, &env),
                    }
                }
                let self_ty = nominal_self_type(&decl.name, &decl.generics, true);
                self.members(self_ty, &decl.generics, &decl.assoc_types, &decl.consts, &decl.methods);
            }
            Item::Methods(block) => {
                let target = self.ty(&block.target, &generic_substitutions(&ast::generic_names(&block.generics)));
                self.members(target, &block.generics, &block.assoc_types, &block.consts, &block.methods);
            }
            Item::Trait(decl) => {
                let mut env = generic_substitutions(&ast::generic_names(&decl.generics));
                env.insert("Self".to_string(), Type::Generic("Self".to_string()));
                for default in decl.assoc_types.iter().filter_map(|assoc| assoc.default.as_ref()) {
                    self.ty(default, &env);
                }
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
        let mut env = generic_substitutions(&ast::generic_names(generics));
        env.insert("Self".to_string(), self_ty);
        let mut own = Vec::new();
        for assoc in assoc_types {
            if let Some(ty) = &assoc.default {
                own.push((format!("Self::{}", assoc.name), self.ty(ty, &env)));
            }
        }
        env.extend(own);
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
        let previous = named::set_rigid(named::dim_param_names(owner.iter().chain(generics)));
        for ty in params.iter().map(|param| &param.ty).chain(return_ty) {
            self.ty(ty, &env);
        }
        named::set_rigid(previous);
    }
}
