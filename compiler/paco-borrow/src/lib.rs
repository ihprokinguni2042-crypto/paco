//! Ownership and move analysis for executable frontend features.

use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::marker::PhantomData;
use std::rc::Rc;

use paco_resolve::{LocalId, Locals};

use paco_diag::{Applicability, Diagnostic, Edit, Reporter};
use paco_span::{Node, NodeId, NodeMap, NodeSet, Span};
use paco_syntax::ast::{
    self, Block, ClosureParam, Expr, FnDecl, Item, LetStmt, Literal, MatchArm, Module, Pat, QuoteBody, SelectArm,
    SelectOperation, Stmt, Ty, UnaryOp, Visit, walk_expr,
};
use paco_syntax::generators::{GENERATOR, LENDING_GENERATOR, Lending, lending_generators};

mod closures;
mod imports;
mod lenders;
mod places;
mod room;
mod scopes;
mod tasks;

use closures::{
    ClosureFrame, callee_type, check_closure, check_closure_result, check_closure_stores, check_value_call,
    closure_origins, declare_envs, escaped_env, type_to_ty, value_call_origins,
};
use imports::ImportedNames;
pub use tasks::{TaskLinks, TaskModule, TaskSummary, check_task_needs};
use tasks::{
    check_captures_crossing, check_cell_content, check_channel_crossing, check_result_crossing, check_sent_value,
    check_value_crossing,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct BorrowError;

/// The hidden field that holds what a generator was given.
const GENERATOR_STATE: &str = "$state";

const TEMPORARY_BORROW_OWNER: &str = "<temporary>";

/// The result of [`analyze_module`]: for every scope-exit point in the
/// program, a `Block` whose end is reached or a `return`/`break`/`continue`,
/// the owned, droppable locals live at that point, in reverse declaration
/// order (per design.md's "MIR lowering does not re-derive
/// analysis from scratch" decision).
pub struct DropPlan<'a> {
    points: NodeMap<Vec<LocalId>>,
    tasks: TaskSummary,
    _module: PhantomData<&'a Module>,
}

impl<'a> DropPlan<'a> {
    /// What this module sends between tasks, for [`check_task_needs`].
    pub fn tasks(&self) -> &TaskSummary {
        &self.tasks
    }

    /// Locals to drop when control falls off the end of `block` normally.
    pub fn drops_at_block_end(&self, block: &Block) -> &[LocalId] {
        self.points.get(block).map_or(&[], Vec::as_slice)
    }

    /// Locals to drop at a `return`/`break`/`continue` expression, covering
    /// every scope the control transfer exits through.
    pub fn drops_at_control_transfer(&self, expr: &Expr) -> &[LocalId] {
        self.points.get(expr).map_or(&[], Vec::as_slice)
    }
}

/// Borrow-checks `module`, returning the same diagnostics as [`check_module`]
/// but also the computed [`DropPlan`].
pub fn analyze_module<'a>(module: &'a Module, reporter: &mut Reporter) -> Result<DropPlan<'a>, BorrowError> {
    analyze_module_with_imports(module, &[], reporter)
}

pub fn analyze_module_with_imports<'a>(
    module: &'a Module,
    imports: &[(String, &Module)],
    reporter: &mut Reporter,
) -> Result<DropPlan<'a>, BorrowError> {
    let typed = paco_types::infer_module_with_imports(module, imports, &mut Reporter::new()).ok();
    analyze_typed_module(module, imports, typed.as_ref(), reporter)
}

/// Borrow-checks `module` with the type checker's resolved types, which
/// decide whether an unannotated binding copies or moves.
pub fn analyze_typed_module<'a>(
    module: &'a Module,
    imports: &[(String, &Module)],
    typed: Option<&paco_types::TypedModule<'_>>,
    reporter: &mut Reporter,
) -> Result<DropPlan<'a>, BorrowError> {
    let program = run_checks(module, imports, typed, reporter);
    if reporter.has_errors() {
        Err(BorrowError)
    } else {
        Ok(DropPlan { points: program.drops.into_inner(), tasks: program.tasks.into_inner(), _module: PhantomData })
    }
}

pub fn check_module(module: &Module, reporter: &mut Reporter) -> Result<(), BorrowError> {
    analyze_module(module, reporter).map(|_| ())
}

pub fn check_module_with_imports(
    module: &Module,
    imports: &[(String, &Module)],
    reporter: &mut Reporter,
) -> Result<(), BorrowError> {
    analyze_module_with_imports(module, imports, reporter).map(|_| ())
}

pub fn check_typed_module(
    module: &Module,
    imports: &[(String, &Module)],
    typed: &paco_types::TypedModule<'_>,
    reporter: &mut Reporter,
) -> Result<TaskSummary, BorrowError> {
    analyze_typed_module(module, imports, Some(typed), reporter).map(|plan| plan.tasks)
}

fn run_checks(
    module: &Module,
    imports: &[(String, &Module)],
    typed: Option<&paco_types::TypedModule<'_>>,
    reporter: &mut Reporter,
) -> Program {
    let mut program = Program::from_module_with_imports(module, imports);
    if let Some(typed) = typed {
        program.expr_types = Rc::clone(typed.expr_types());
        program.referent_matches = Rc::new(typed.referent_matches().clone());
        program.value_calls = Rc::new(typed.value_calls().clone());
        program.borrowed_matches = Rc::new(typed.borrowed_matches().clone());
        let mut coerced = NodeSet::new();
        typed.coerced().for_each(|expr| coerced.insert(expr));
        program.coerced = Rc::new(coerced);
        program.seen_through = Rc::new(typed.seen_through().clone());
        program.union_bases = Rc::new(typed.union_bases().clone());
        let mut calls =
            TraitCalls { typed, resolved: NodeMap::new(), trait_paths: NodeSet::new(), string_consts: NodeSet::new() };
        calls.visit_module(module);
        program.trait_calls = Rc::new(calls.resolved);
        program.trait_paths = Rc::new(calls.trait_paths);
        program.string_consts = Rc::new(calls.string_consts);
        program.captures = Rc::new(typed.captures().clone());
        program.scope_roles = Rc::new(typed.scope_roles().clone());
        program.opened = Rc::new(typed.opened().clone());
        program.tasks = RefCell::new(TaskSummary::new(module, typed));
    }
    let check_function = |function: &FnDecl, owner: Option<&str>, generics: &[_], reporter: &mut Reporter| {
        if let Some(typed) = typed {
            program.item.replace(tasks::item_key(function, typed));
            let callbacks = typed.lending_callbacks(function);
            let ids = callbacks.iter().filter_map(|(param, _)| program.locals.pat(&param.pattern));
            program.lending_callbacks.replace(ids.collect());
        }
        check_function(function, owner, generics, &program, reporter);
        if let Some(typed) = typed {
            tasks::check_object_coercions(function, typed, &program, reporter);
        }
    };
    for item in &module.items {
        match item {
            Item::Fn(function) => check_function(function, None, &[], reporter),
            Item::Struct(decl) => {
                check_constants(&decl.consts, &program, reporter);
                for method in &decl.methods {
                    check_function(method, Some(decl.name.as_str()), &decl.generics, reporter);
                }
            }
            Item::Enum(decl) => {
                check_constants(&decl.consts, &program, reporter);
                for method in &decl.methods {
                    check_function(method, Some(decl.name.as_str()), &decl.generics, reporter);
                }
            }
            Item::Methods(block) => {
                check_constants(&block.consts, &program, reporter);
                for method in &block.methods {
                    check_function(method, type_name(&block.target).as_deref(), &block.generics, reporter);
                    if let Some(trait_ref) = &block.trait_ref {
                        lenders::check_trait_method(method, trait_ref, &program, reporter);
                    }
                }
            }
            Item::Const(decl) => check_constants(std::slice::from_ref(decl), &program, reporter),
            Item::Trait(_) | Item::Use(_) | Item::Extern(_) => {}
        }
    }
    program
}

/// What the type checker resolved each trait method call to, by the
/// call's receiver, or by its type when it has none.
struct TraitCalls<'t> {
    typed: &'t paco_types::TypedModule<'t>,
    resolved: NodeMap<paco_types::TraitCall>,
    trait_paths: NodeSet,
    /// The paths to a constant that is a `string`.
    string_consts: NodeSet,
}

impl Visit for TraitCalls<'_> {
    fn visit_expr(&mut self, expr: &Expr) {
        if self.typed.const_path(expr).is_some() && self.typed.type_of(expr) == Some(&paco_types::Type::String) {
            self.string_consts.insert(expr);
        }
        if let Some(call) = self.typed.trait_call(expr) {
            let key = match expr {
                Expr::MethodCall { receiver, .. } | Expr::Call { callee: receiver, .. } => receiver.node(),
                Expr::Binary { left, .. } => left.node(),
                Expr::AssociatedCall { ty, args, .. } if call.receiver_is_argument => {
                    self.trait_paths.insert(ty);
                    args.first().and_then(Node::node)
                }
                Expr::AssociatedCall { ty, .. } => ty.node(),
                _ => None,
            };
            if key.is_some() {
                self.resolved.insert(key, call.clone());
            }
        }
        walk_expr(self, expr);
    }
}

#[derive(Clone, Debug, Default)]
struct Program {
    functions: HashMap<String, FunctionSignature>,
    /// The `iter fn`s that lend their items.
    lending: Lending,
    methods: HashMap<(String, String), FunctionSignature>,
    /// The names `methods` has the methods of qualified blocks under, by type
    /// and by the name a call writes.
    block_methods: HashMap<(String, String), Vec<String>>,
    /// See [`TraitCalls`].
    trait_calls: Rc<NodeMap<paco_types::TraitCall>>,
    /// The types of the calls written `Trait::method(receiver, ..)`.
    /// The expressions used as what their boxes hold, and so typed, with the
    /// type each has itself.
    opened: Rc<NodeMap<paco_types::SeeThrough>>,
    /// The module declares a `Box` of its own.
    own_box: bool,
    trait_paths: Rc<NodeSet>,
    /// See [`TraitCalls`].
    string_consts: Rc<NodeSet>,
    fields: HashMap<(String, String), Ty>,
    /// The field names of each variant that names its fields, in the order of
    /// `variants`.
    variant_names: HashMap<(String, String), Vec<String>>,
    variants: HashMap<(String, String), Vec<Ty>>,
    type_params: HashMap<String, Vec<String>>,
    /// What `room` has worked out, by type.
    reached: RefCell<HashMap<String, Rc<room::Reach>>>,
    drops: RefCell<NodeMap<Vec<LocalId>>>,
    locals: Rc<Locals>,
    /// The shape intrinsics of `Shaped` types (`x.dim(0)`, `x.as_dims()`),
    /// which borrow their receiver; the others consume it.
    intrinsics: HashMap<String, FunctionSignature>,
    /// Each struct's declared `type Tangent`.
    tangents: HashMap<String, Ty>,
    /// Functions marked `#[builtin(grad)]`.
    grads: HashSet<String>,
    /// `stdlib::test`'s nine `#[builtin(assert)]`/`#[builtin(assert_eq)]`/etc.
    /// functions: their arguments are read, never consumed (like `print`'s),
    /// since the compiler's own replacement only compares and formats them.
    test_asserts: HashSet<String>,
    /// User types marked `#[derive(Copy)]`, by plain and qualified name.
    copy_types: HashSet<String>,
    /// User types declaring `fn drop(&mut self)`, by plain and qualified name.
    drop_types: HashSet<String>,
    /// Iterator types whose items borrow what the iterator borrows, not the
    /// iterator itself, by plain and qualified name.
    detached: HashSet<String>,
    /// Each trait's methods, for a receiver whose type is a type parameter.
    /// The module's own trait shadows an imported one of the same name, as in
    /// `paco-types`.
    traits: HashMap<String, HashMap<String, FunctionSignature>>,
    expr_types: Rc<NodeMap<paco_types::Type>>,
    referent_matches: Rc<NodeSet>,
    value_calls: Rc<NodeSet>,
    borrowed_matches: Rc<NodeMap<bool>>,
    /// Expressions converted to a trait object where they are used.
    coerced: Rc<NodeSet>,
    /// Receivers and field bases used through `Rc`s and `Arc`s, and how many.
    seen_through: Rc<NodeMap<usize>>,
    /// Each union a field is taken from. Its fields share their memory.
    union_bases: Rc<NodeSet>,
    /// How each closure captures the outer locals it names.
    captures: Rc<NodeMap<paco_types::Captures>>,
    /// Each closure written in a call of `scope` or `Scope::spawn`.
    scope_roles: Rc<NodeMap<paco_types::ScopeRole>>,
    /// What `TypedModule::lending_callbacks` gives for the function being checked.
    lending_callbacks: RefCell<HashSet<LocalId>>,
    /// The scopes each task closure may belong to, once its call is reached;
    /// `None` when one isn't known.
    task_scopes: RefCell<NodeMap<Option<Vec<Rc<scopes::OpenScope>>>>>,
    /// What the value of each block borrows, as found where its check ended.
    block_origins: RefCell<NodeMap<Vec<BorrowOrigin>>>,
    /// The hidden local that holds each closure's environment.
    envs: RefCell<NodeMap<LocalId>>,
    hidden_locals: Cell<u32>,
    /// Closures checked as code that another task runs.
    crossed: RefCell<NodeSet>,
    tasks: RefCell<TaskSummary>,
    /// What the value of each checked `loop` borrows, by its body.
    loop_values: RefCell<NodeMap<Vec<BorrowOrigin>>>,
    /// The function being checked, as `tasks` names it.
    item: RefCell<String>,
}

impl Program {
    /// Whether `call` is a `value(..)` that calls the value's `call` method.
    fn calls_value(&self, call: &Expr) -> bool {
        self.value_calls.contains(call)
    }

    fn from_module_with_imports(module: &Module, imports: &[(String, &Module)]) -> Self {
        let mut program = Self { locals: Rc::new(paco_resolve::resolve_locals([module])), ..Self::default() };
        program.own_box = module.items.iter().any(|item| match item {
            Item::Struct(decl) => decl.name == paco_types::BOX,
            Item::Enum(decl) => decl.name == paco_types::BOX,
            _ => false,
        });
        let modules =
            || std::iter::once(("", module)).chain(imports.iter().map(|(name, module)| (name.as_str(), *module)));
        program.detached = paco_syntax::iteration::detached_iterators(modules());
        program.lending = lending_generators(modules().map(|(_, module)| module), &program.detached);
        program.register_prelude();
        let types = Rc::new(imports::type_names(modules().map(|(_, module)| module)));
        program.separate_prelude_params(&ImportedNames::of(module, "", &types));
        program.collect_items(module, "");
        for (qualifier, imported_module) in imports {
            program.collect_pub_items(
                imported_module,
                &ImportedNames::of(imported_module, qualifier, &types),
                qualifier,
            );
        }
        for (ty, method) in program.methods.keys() {
            let base = ast::base_method_name(method);
            if base != method {
                program.block_methods.entry((ty.clone(), base.to_string())).or_default().push(method.clone());
            }
        }
        program.block_methods.values_mut().for_each(|names| names.sort());
        program
    }

    /// `method` of the type `name`; `site` is the receiver of the call, or the
    /// type an associated call names.
    fn method(&self, name: &str, method: &str, site: Option<NodeId>) -> Option<&FunctionSignature> {
        let get = |method: &str| self.methods.get(&(name.to_string(), method.to_string()));
        let resolved = self.trait_calls.get(site).filter(|call| call.method == method);
        // The body a trait gives the method, which the type inherits.
        let inherited = || {
            self.traits
                .get(paco_types::trait_name(&resolved.filter(|call| call.inherits.is_some())?.trait_id))?
                .get(method)
        };
        resolved.and_then(|call| get(call.target.as_deref()?)).or_else(inherited).or_else(|| get(method)).or_else(
            || self.block_methods.get(&(name.to_string(), method.to_string()))?.iter().find_map(|key| get(key)),
        )
    }

    /// Whether `Self` is the borrow `receiver` gives, in the default method the
    /// call runs: a `&mut I` is an iterator, so `(&mut it).take(2)` moves the
    /// borrow and leaves `it` where it is.
    fn takes_borrow_as_self(&self, receiver: &Expr, method: &str) -> bool {
        self.trait_calls.get(receiver).is_some_and(|call| {
            call.method == method && matches!(call.inherits, Some(paco_types::Type::Borrow { mutable: true, .. }))
        })
    }

    /// The name and signature of the imported function that
    /// `module::function(..)` calls, which parses like a call of a type's.
    fn module_function(&self, ty: &Ty, function: &str) -> Option<(String, &FunctionSignature)> {
        let Ty::Path(path, _) = ty else { return None };
        let name = format!("{}::{function}", path.join("::"));
        self.functions.get(&name).map(|signature| (name, signature))
    }

    /// `function` as `ty::function(..)` calls it.
    fn associated(&self, ty: &Ty, function: &str) -> Option<&FunctionSignature> {
        self.method(&type_name(ty)?, function, ty.node())
    }

    /// The receiver and arguments of `Trait::method(receiver, ..)`, which is
    /// checked as `receiver.method(..)`.
    fn trait_path_receiver<'e>(&self, ty: &Ty, args: &'e [Expr]) -> Option<(&'e Expr, &'e [Expr])> {
        self.trait_paths.contains(ty).then(|| args.split_first())?
    }

    /// What `expr`, an owned `Box` that auto-dereference goes through, holds.
    /// Like a borrow, that lets nothing be moved out.
    fn opens_owned_box(&self, expr: &Expr) -> bool {
        self.opened.get(expr).is_some_and(|seen| !matches!(seen.raw, paco_types::Type::Borrow { .. }))
    }

    /// Whether `expr` is a `Box` this expression can own, so that `*expr` may
    /// move the value out of it.
    fn is_box(&self, expr: &Expr) -> bool {
        self.expr_types.get(expr).is_some_and(|ty| self.boxes(ty))
    }

    fn boxes(&self, ty: &paco_types::Type) -> bool {
        matches!(ty, paco_types::Type::Struct(name, _) if name == paco_types::BOX) && !self.own_box
    }

    /// The trait of `expr`, a `dyn Trait`, a `Box`, `Rc` or `Arc` of a `dyn Trait` or a
    /// borrow of one, when `method` is the trait's and not the pointer's.
    fn object_trait(&self, expr: &Expr, method: &str) -> Option<&str> {
        let mut ty = used_type(expr, self)?;
        while let paco_types::Type::Borrow { ty: referent, .. } = ty {
            ty = referent;
        }
        if let paco_types::Type::Dyn(name) = ty {
            return Some(name);
        }
        let (owner, name) = paco_types::dyn_owner(ty)?;
        (owner == paco_types::BOX || !matches!(method, "clone" | "strong_count")).then_some(name)
    }

    fn note_grad(&mut self, name: &str, function: &FnDecl) {
        if function.attrs.iter().any(|attr| {
            attr.name == "builtin"
                && matches!(attr.args.first(), Some(paco_syntax::ast::AttributeArg::Path(path, _)) if path == &["grad"])
        }) {
            self.grads.insert(name.to_string());
        }
    }

    fn note_test_assert(&mut self, name: &str, function: &FnDecl) {
        const TEST_ASSERT_BUILTINS: &[&str] = &[
            "assert",
            "assert_eq",
            "assert_ne",
            "assert_true",
            "assert_false",
            "assert_some",
            "assert_none",
            "assert_ok",
            "assert_err",
        ];
        if function.attrs.iter().any(|attr| {
            attr.name == "builtin"
                && matches!(attr.args.first(), Some(paco_syntax::ast::AttributeArg::Path(path, _)) if path.len() == 1 && TEST_ASSERT_BUILTINS.contains(&path[0].as_str()))
        }) {
            self.test_asserts.insert(name.to_string());
        }
    }

    fn note_copy(&mut self, name: &str, plain: &str, is_copy: bool) {
        if is_copy {
            self.copy_types.insert(name.to_string());
            self.copy_types.insert(plain.to_string());
        }
    }

    fn note_variant(&mut self, owner: &str, variant: &ast::EnumVariant, imported: &ImportedNames) {
        let key = (owner.to_string(), variant.name.clone());
        let names = variant.fields.names().into_iter().map(str::to_string).collect();
        self.variant_names.insert(key.clone(), names);
        let types = variant.fields.types().into_iter().map(|ty| imported.qualified(ty)).collect();
        self.variants.insert(key, types);
    }

    /// A public type can hold a borrow through a private one.
    fn note_private_struct(&mut self, name: &str, decl: &ast::StructDecl, imported: &ImportedNames) {
        let imported = imported.inside(&decl.generics);
        self.type_params.entry(name.to_string()).or_insert_with(|| imported.params(&decl.generics));
        for field in &decl.fields {
            self.fields.insert((name.to_string(), field.name.clone()), imported.qualified(&field.ty));
        }
    }

    fn note_trait(&mut self, decl: &ast::TraitDecl, imported: &ImportedNames) {
        let imported = imported.inside(&decl.generics);
        self.traits.entry(decl.name.clone()).or_insert_with(|| {
            decl.methods
                .iter()
                .map(|method| {
                    let imported = imported.inside(&method.generics);
                    let signature = FunctionSignature {
                        generics: imported.params(&method.generics),
                        params: method.params.iter().map(|param| imported.qualified(&param.ty)).collect(),
                        return_ty: method.return_ty.as_ref().map(|ty| imported.qualified(ty)),
                    };
                    (method.name.clone(), signature)
                })
                .collect()
        });
    }

    /// A generator holds what its `iter fn` was given, which its type does not
    /// say, and drops it with locals that may use it.
    fn register_generators(&mut self, item: Ty, root: Span) {
        let borrow = |mutable, ty| Ty::Borrow { mutable, lifetime: None, ty: Box::new(ty), span: root };
        for (name, mutable) in [(GENERATOR, false), (LENDING_GENERATOR, true)] {
            let key = |member: &str| (name.to_string(), member.to_string());
            let next = FunctionSignature {
                generics: Vec::new(),
                params: vec![borrow(mutable, Ty::Path(vec!["Self".to_string()], root))],
                return_ty: Some(Ty::Generic { path: vec!["Option".to_string()], args: vec![item.clone()], span: root }),
            };
            self.methods.insert(key("next"), next);
            self.type_params.insert(name.to_string(), vec!["T".to_string()]);
            self.fields.insert(key(GENERATOR_STATE), borrow(true, Ty::Tuple(Vec::new(), root)));
            self.drop_types.insert(name.to_string());
        }
    }

    fn note_drop(&mut self, name: &str, plain: &str, methods: &[FnDecl]) {
        if methods.iter().any(|method| method.name == "drop") {
            self.drop_types.insert(name.to_string());
            self.drop_types.insert(plain.to_string());
        }
    }

    fn note_tangent(&mut self, name: &str, decl: &paco_syntax::ast::StructDecl) {
        if let Some(tangent) =
            decl.assoc_types.iter().find(|assoc| assoc.name == "Tangent").and_then(|assoc| assoc.default.clone())
        {
            self.tangents.insert(name.to_string(), tangent);
        }
    }

    fn note_block_tangent(&mut self, name: &str, block: &ast::MethodsBlock) {
        let tangent = block.assoc_types.iter().find(|assoc| assoc.name == "Tangent");
        if let Some(tangent) = tangent.and_then(|assoc| assoc.default.clone()) {
            self.tangents.insert(name.to_string(), tangent);
        }
    }

    /// `grad(f, inputs)`'s type, `(f's result, the tangents of its
    /// parameters)`: a type whose `Tangent` is itself keeps its arguments.
    fn grad_result_ty(&self, args: &[Expr], span: Span) -> Option<Ty> {
        let [Expr::Ident(name, _), _] = args else { return None };
        let signature = self.functions.get(name)?;
        let strip = |ty: &Ty| match ty {
            Ty::Borrow { ty, .. } => (**ty).clone(),
            other => other.clone(),
        };
        let output = match &signature.return_ty {
            Some(ty) => ty.clone(),
            None => signature
                .params
                .iter()
                .find_map(|param| matches!(param, Ty::Borrow { mutable: true, .. }).then(|| strip(param)))?,
        };
        let tangent = |param: &Ty| {
            let param = strip(param);
            let head = match &param {
                Ty::Path(path, _) | Ty::Generic { path, .. } => path.join("::"),
                _ => return param,
            };
            match self.tangents.get(&head) {
                Some(tangent @ (Ty::Path(path, _) | Ty::Generic { path, .. })) if path.join("::") != head => {
                    tangent.clone()
                }
                _ => param,
            }
        };
        let gradients: Vec<Ty> = signature.params.iter().map(tangent).collect();
        let gradients = match gradients.as_slice() {
            [single] => single.clone(),
            _ => Ty::Tuple(gradients, span),
        };
        Some(Ty::Tuple(vec![output, gradients], span))
    }

    fn collect_items(&mut self, module: &Module, qualifier: &str) {
        let key = |name: &str| if qualifier.is_empty() { name.to_string() } else { format!("{qualifier}::{name}") };
        for item in &module.items {
            match item {
                Item::Fn(function) => {
                    let name = key(&function.name);
                    self.note_grad(&name, function);
                    self.note_test_assert(&name, function);
                    self.functions.insert(name, FunctionSignature::of(function, &self.lending));
                }
                Item::Struct(decl) => {
                    let name = key(&decl.name);
                    self.note_copy(&name, &decl.name, decl.is_copy());
                    self.note_drop(&name, &decl.name, &decl.methods);
                    self.note_tangent(&name, decl);
                    self.type_params.insert(name.clone(), paco_syntax::ast::generic_names(&decl.generics));
                    for field in &decl.fields {
                        self.fields.insert((name.clone(), field.name.clone()), field.ty.clone());
                    }
                    for method in &decl.methods {
                        self.methods
                            .insert((name.clone(), method.name.clone()), FunctionSignature::of(method, &self.lending));
                    }
                }
                Item::Enum(decl) => {
                    let name = key(&decl.name);
                    self.note_copy(&name, &decl.name, ast::has_derive(&decl.attrs, "Copy"));
                    self.note_drop(&name, &decl.name, &decl.methods);
                    self.type_params.insert(name.clone(), paco_syntax::ast::generic_names(&decl.generics));
                    for variant in &decl.variants {
                        self.note_variant(&name, variant, &ImportedNames::default());
                    }
                    for method in &decl.methods {
                        self.methods
                            .insert((name.clone(), method.name.clone()), FunctionSignature::of(method, &self.lending));
                    }
                }
                Item::Methods(block) => {
                    if let Some(name) = type_name(&block.target) {
                        let name = key(&name);
                        self.note_block_tangent(&name, block);
                        if block.methods.iter().any(|method| method.name == "drop") {
                            self.drop_types.insert(name.clone());
                            self.drop_types.insert(type_name(&block.target).unwrap_or_default());
                        }
                        for method in &block.methods {
                            self.methods.insert(
                                (name.clone(), method.name.clone()),
                                FunctionSignature::of(method, &self.lending),
                            );
                        }
                    }
                }
                Item::Trait(decl) => self.note_trait(decl, &ImportedNames::default()),
                Item::Use(_) | Item::Const(_) | Item::Extern(_) => {}
            }
        }
    }

    fn collect_pub_items(&mut self, module: &Module, names: &ImportedNames, qualifier: &str) {
        let key = |name: &str| if qualifier.is_empty() { name.to_string() } else { format!("{qualifier}::{name}") };
        for item in &module.items {
            match item {
                Item::Fn(function) if function.is_pub => {
                    let name = key(&function.name);
                    if self.functions.contains_key(&name) {
                        continue;
                    }
                    self.note_grad(&name, function);
                    self.note_test_assert(&name, function);
                    self.functions.insert(name, names.signature(function, &self.lending));
                }
                Item::Struct(decl) if decl.is_pub => {
                    let name = key(&decl.name);
                    if self.type_params.contains_key(&name) {
                        continue;
                    }
                    let names = names.inside(&decl.generics);
                    self.note_copy(&name, &decl.name, decl.is_copy());
                    self.note_drop(&name, &decl.name, &decl.methods);
                    self.note_tangent(&name, decl);
                    self.note_tangent(&decl.name, decl);
                    self.type_params.insert(name.clone(), names.params(&decl.generics));
                    for field in &decl.fields {
                        self.fields.insert((name.clone(), field.name.clone()), names.qualified(&field.ty));
                    }
                    for method in &decl.methods {
                        self.methods
                            .entry((name.clone(), method.name.clone()))
                            .or_insert_with(|| names.signature(method, &self.lending));
                        if name != decl.name {
                            self.methods
                                .entry((decl.name.clone(), method.name.clone()))
                                .or_insert_with(|| names.signature(method, &self.lending));
                        }
                    }
                }
                Item::Enum(decl) if decl.is_pub => {
                    let name = key(&decl.name);
                    if self.type_params.contains_key(&name) {
                        continue;
                    }
                    let names = names.inside(&decl.generics);
                    self.note_copy(&name, &decl.name, ast::has_derive(&decl.attrs, "Copy"));
                    self.note_drop(&name, &decl.name, &decl.methods);
                    self.type_params.insert(name.clone(), names.params(&decl.generics));
                    for variant in &decl.variants {
                        self.note_variant(&name, variant, &names);
                    }
                    for method in &decl.methods {
                        self.methods
                            .entry((name.clone(), method.name.clone()))
                            .or_insert_with(|| names.signature(method, &self.lending));
                        if name != decl.name {
                            self.methods
                                .entry((decl.name.clone(), method.name.clone()))
                                .or_insert_with(|| names.signature(method, &self.lending));
                        }
                    }
                }
                Item::Methods(block) => {
                    if let Some(name) = type_name(&block.target) {
                        let qualified = key(&name);
                        let names = names.inside(&block.generics);
                        self.note_block_tangent(&name, block);
                        self.note_block_tangent(&qualified, block);
                        if block.methods.iter().any(|method| method.name == "drop") {
                            self.drop_types.insert(name.clone());
                            self.drop_types.insert(qualified.clone());
                        }
                        for method in &block.methods {
                            self.methods
                                .entry((name.clone(), method.name.clone()))
                                .or_insert_with(|| names.signature(method, &self.lending));
                            self.methods
                                .entry((qualified.clone(), method.name.clone()))
                                .or_insert_with(|| names.signature(method, &self.lending));
                        }
                    }
                }
                Item::Struct(decl) => self.note_private_struct(&key(&decl.name), decl, names),
                Item::Enum(decl) => {
                    let (name, names) = (key(&decl.name), names.inside(&decl.generics));
                    self.type_params.entry(name.clone()).or_insert_with(|| names.params(&decl.generics));
                    for variant in &decl.variants {
                        self.note_variant(&name, variant, &names);
                    }
                }
                Item::Trait(decl) if decl.is_pub => self.note_trait(decl, names),
                _ => {}
            }
        }
    }

    /// The prelude (RFC 0013, the prelude), mirroring `paco_types::Program::register_prelude` —
    /// paco-borrow keeps its own parallel signature tables (syntax `Ty`, not
    /// the type checker's `Type`), so these builtins need registering here
    /// too for `tx.send(value)`-style calls to resolve to a known,
    /// receiver-borrowing method instead of the conservative "unknown
    /// method, consume the receiver" default.
    fn register_prelude(&mut self) {
        let root = Span::new_root(0, 0);
        let self_ref = Ty::Borrow {
            mutable: false,
            lifetime: None,
            ty: Box::new(Ty::Path(vec!["Self".to_string()], root)),
            span: root,
        };
        self.register_dims_intrinsics(root, &self_ref);
        let t = || Ty::Path(vec!["T".to_string()], root);
        self.functions.insert(
            "channel".to_string(),
            FunctionSignature {
                generics: vec!["T".to_string()],
                params: vec![Ty::Path(vec!["i64".to_string()], root)],
                return_ty: Some(Ty::Tuple(
                    vec![
                        Ty::Generic { path: vec!["Sender".to_string()], args: vec![t()], span: root },
                        Ty::Generic { path: vec!["Receiver".to_string()], args: vec![t()], span: root },
                    ],
                    root,
                )),
            },
        );
        let result_of = |ok: Ty, err_name: &str| Ty::Generic {
            path: vec!["Result".to_string()],
            args: vec![ok, Ty::Path(vec![err_name.to_string()], root)],
            span: root,
        };
        self.methods.insert(
            ("Sender".to_string(), "send".to_string()),
            FunctionSignature {
                generics: Vec::new(),
                params: vec![self_ref.clone(), t()],
                return_ty: Some(result_of(Ty::Tuple(Vec::new(), root), "SendError")),
            },
        );
        self.methods.insert(
            ("Sender".to_string(), "close".to_string()),
            FunctionSignature { generics: Vec::new(), params: vec![self_ref.clone()], return_ty: None },
        );
        self.methods.insert(
            ("Sender".to_string(), "clone".to_string()),
            FunctionSignature {
                generics: Vec::new(),
                params: vec![self_ref.clone()],
                return_ty: Some(Ty::Generic { path: vec!["Sender".to_string()], args: vec![t()], span: root }),
            },
        );
        self.methods.insert(
            ("Receiver".to_string(), "recv".to_string()),
            FunctionSignature {
                generics: Vec::new(),
                params: vec![self_ref.clone()],
                return_ty: Some(result_of(t(), "RecvError")),
            },
        );
        self.methods.insert(
            ("JoinHandle".to_string(), "join".to_string()),
            FunctionSignature {
                generics: Vec::new(),
                params: vec![Ty::Path(vec!["Self".to_string()], root)],
                return_ty: Some(result_of(t(), "TaskPanic")),
            },
        );
        self.register_generators(t(), root);
        self.register_comptime_builtins(root);
        for (name, method, mutable) in [("slice_as_ptr", "as_ptr", false), ("slice_as_mut_ptr", "as_mut_ptr", true)] {
            let signature = FunctionSignature {
                generics: vec!["T".to_string()],
                params: vec![Ty::Borrow {
                    mutable,
                    lifetime: None,
                    ty: Box::new(Ty::Slice(Box::new(t()), root)),
                    span: root,
                }],
                return_ty: Some(Ty::RawPointer { mutable, ty: Box::new(t()), span: root }),
            };
            self.functions.insert(name.to_string(), signature.clone());
            self.methods.insert((paco_types::SLICE_TYPE_NAME.to_string(), method.to_string()), signature);
        }
        self.register_shared_cells(root, &self_ref);
        if !self.own_box {
            self.register_box(root);
        }
        self.register_prelude_iteration_methods();
    }

    /// The prelude calls its type parameters `T` and `R`, which a program may
    /// call a type of its own.
    fn separate_prelude_params(&mut self, names: &ImportedNames) {
        let names = names.with_params(&["T".to_string(), "R".to_string()]);
        self.functions.values_mut().chain(self.methods.values_mut()).for_each(|signature| names.separate(signature));
        self.type_params.values_mut().for_each(|params| names.rename(params));
        self.fields.values_mut().for_each(|ty| names.qualify(ty));
    }

    fn register_box(&mut self, root: Span) {
        let t = Ty::Path(vec!["T".to_string()], root);
        let name = paco_types::BOX.to_string();
        let new = FunctionSignature {
            generics: vec!["T".to_string()],
            params: vec![t.clone()],
            return_ty: Some(Ty::Generic { path: vec![name.clone()], args: vec![t], span: root }),
        };
        self.methods.insert((name.clone(), "new".to_string()), new);
        self.type_params.insert(name, vec!["T".to_string()]);
    }

    /// The methods of `Rc`, `Arc` and the cells, as `paco-types` declares them.
    fn register_shared_cells(&mut self, root: Span, self_ref: &Ty) {
        let t = || Ty::Path(vec!["T".to_string()], root);
        let r = || Ty::Path(vec!["R".to_string()], root);
        let generic = |name: &str| Ty::Generic { path: vec![name.to_string()], args: vec![t()], span: root };
        let borrow = |mutable| Ty::Borrow { mutable, lifetime: None, ty: Box::new(t()), span: root };
        let mut method = |owner: &str, name: &str, generics: &[&str], params: Vec<Ty>, return_ty: Option<Ty>| {
            let generics = generics.iter().map(|name| (*name).to_string()).collect();
            self.methods
                .insert((owner.to_string(), name.to_string()), FunctionSignature { generics, params, return_ty });
        };
        for name in ["Rc", "Arc", "Cell", "RefCell", "Mutex", "RwLock"] {
            method(name, "new", &["T"], vec![t()], Some(generic(name)));
        }
        for name in ["Rc", "Arc"] {
            method(name, "get", &[], vec![self_ref.clone()], Some(borrow(false)));
            method(name, "clone", &[], vec![self_ref.clone()], Some(generic(name)));
            let count = Ty::Path(vec!["i64".to_string()], root);
            method(name, "strong_count", &[], vec![self_ref.clone()], Some(count));
        }
        method("Cell", "get", &[], vec![self_ref.clone()], Some(t()));
        for name in ["RefCell", "Mutex", "RwLock"] {
            for (callback, mutable) in [("read", false), ("update", true)] {
                let f = Ty::Fn {
                    params: vec![borrow(mutable)],
                    return_ty: Some(Box::new(r())),
                    extern_abi: None,
                    is_unsafe: false,
                    is_move: false,
                    span: root,
                };
                method(name, callback, &["R"], vec![self_ref.clone(), f], Some(r()));
            }
        }
        for name in ["Mutex", "RwLock"] {
            let bool = Ty::Path(vec!["bool".to_string()], root);
            method(name, "is_poisoned", &[], vec![self_ref.clone()], Some(bool));
        }
        for name in ["Cell", "RefCell", "Mutex", "RwLock"] {
            method(name, "set", &[], vec![self_ref.clone(), t()], None);
            method(name, "replace", &[], vec![self_ref.clone(), t()], Some(t()));
        }
    }

    /// `next` and `message` read a handle or a panic through `&self`, so the
    /// borrow checker must not treat the call as consuming it.
    fn register_prelude_iteration_methods(&mut self) {
        let root = Span::new_root(0, 0);
        let self_ref = Ty::Borrow {
            mutable: false,
            lifetime: None,
            ty: Box::new(Ty::Path(vec!["Self".to_string()], root)),
            span: root,
        };
        let t = || Ty::Path(vec!["T".to_string()], root);
        self.methods.insert(
            ("Receiver".to_string(), "next".to_string()),
            FunctionSignature {
                generics: Vec::new(),
                params: vec![self_ref.clone()],
                return_ty: Some(Ty::Generic { path: vec!["Option".to_string()], args: vec![t()], span: root }),
            },
        );
        self.methods.insert(
            ("TaskPanic".to_string(), "message".to_string()),
            FunctionSignature {
                generics: Vec::new(),
                params: vec![self_ref.clone()],
                return_ty: Some(Ty::Path(vec!["string".to_string()], root)),
            },
        );
        self.methods.insert(
            ("TaskPanic".to_string(), "is_cancelled".to_string()),
            FunctionSignature {
                generics: Vec::new(),
                params: vec![self_ref],
                return_ty: Some(Ty::Path(vec!["bool".to_string()], root)),
            },
        );
    }

    fn register_dims_intrinsics(&mut self, root: Span, self_ref: &Ty) {
        let i64_ty = || Ty::Path(vec!["i64".to_string()], root);
        self.intrinsics.insert(
            "dim".to_string(),
            FunctionSignature {
                generics: Vec::new(),
                params: vec![self_ref.clone(), i64_ty()],
                return_ty: Some(i64_ty()),
            },
        );
        self.intrinsics.insert(
            "as_dims".to_string(),
            FunctionSignature {
                generics: Vec::new(),
                params: vec![self_ref.clone()],
                return_ty: Some(Ty::Generic {
                    path: vec!["Result".to_string()],
                    args: vec![self_ref.clone(), Ty::Path(vec!["DimError".to_string()], root)],
                    span: root,
                }),
            },
        );
    }

    fn register_comptime_builtins(&mut self, root: Span) {
        // `phase-9-comptime` Decisions 6-7: without these, `expr_ty`
        // can't determine a call to any of them's return type (they are
        // builtins, never a declared `Item::Fn`) — silently defaulting
        // every method call on the result (e.g. `for field in
        // fields_of(t) { .. }`'s desugared `.next()` call) to a *move*,
        // since `method_signature` then has no receiver type to look up
        // and `receiver_is_borrowed` falls back to `false`. Found via
        // task 7.1/7.2's own `for field in fields_of(t) { .. }` loop
        // spuriously failing borrow-check with "loop body may move
        // `$paco_for_iter_N` on more than one iteration".
        self.functions.insert(
            "fields_of".to_string(),
            FunctionSignature {
                generics: Vec::new(),
                params: vec![Ty::Path(vec!["type".to_string()], root)],
                return_ty: Some(Ty::Path(vec!["FieldIter".to_string()], root)),
            },
        );
        self.functions.insert(
            "variants_of".to_string(),
            FunctionSignature {
                generics: Vec::new(),
                params: vec![Ty::Path(vec!["type".to_string()], root)],
                return_ty: Some(Ty::Path(vec!["VariantIter".to_string()], root)),
            },
        );
        self.functions.insert(
            "is_enum".to_string(),
            FunctionSignature {
                generics: Vec::new(),
                params: vec![Ty::Path(vec!["type".to_string()], root)],
                return_ty: Some(Ty::Path(vec!["bool".to_string()], root)),
            },
        );
        self.functions.insert(
            "type_name".to_string(),
            FunctionSignature {
                generics: Vec::new(),
                params: vec![Ty::Path(vec!["type".to_string()], root)],
                return_ty: Some(Ty::Path(vec!["string".to_string()], root)),
            },
        );
        self.functions.insert(
            "code_to_string".to_string(),
            FunctionSignature {
                generics: Vec::new(),
                params: vec![Ty::Path(vec!["Code".to_string()], root)],
                return_ty: Some(Ty::Path(vec!["string".to_string()], root)),
            },
        );
    }
}

#[derive(Clone, Debug)]
struct FunctionSignature {
    generics: Vec<String>,
    params: Vec<Ty>,
    return_ty: Option<Ty>,
}

impl FunctionSignature {
    fn of(function: &FnDecl, lending: &Lending) -> Self {
        Self {
            generics: paco_syntax::ast::generic_names(&function.generics),
            params: function.params.iter().map(|param| param.ty.clone()).collect(),
            return_ty: lending.result_ty(function),
        }
    }
}

#[derive(Clone, Debug)]
struct BindingState {
    id: LocalId,
    name: String,
    copy: bool,
    ty: Option<Ty>,
    moved_at: Option<Span>,
    move_count: usize,
    /// It was moved on some paths only: its drop still runs on the others.
    maybe_kept: bool,
    /// Its drop runs a `drop` method that may use what it borrows.
    drop_uses: bool,
    borrows: Vec<BorrowBinding>,
}

impl BindingState {
    /// Whether a value whose drop would use its borrows is gone by `position`,
    /// moved on every path, so that its scope no longer drops it.
    fn is_released(&self, position: usize) -> bool {
        self.drop_uses && !self.maybe_kept && self.moved_at.is_some_and(|moved_at| moved_at.start() < position)
    }
}

/// The place a borrow is of: a local, and the fields that lead from it to the
/// part that is borrowed.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Owner {
    id: Option<LocalId>,
    name: String,
    path: Vec<String>,
    /// The local holding the `&mut` that the borrow went through. It is `id`
    /// itself for the part of that local's referent that is borrowed, which
    /// stays borrowed only while the local is used and may outlive it. That
    /// local may also hold a `&`, when what it points to is no local here.
    via: Option<LocalId>,
    /// Whether `id` is a reference and the borrow is of that local itself, as
    /// in `&reference`, and not of what it points to.
    is_reference: bool,
}

impl Owner {
    /// All of a local.
    fn local(id: Option<LocalId>, name: String) -> Self {
        Self { id, name, path: Vec::new(), via: None, is_reference: false }
    }

    fn temporary() -> Self {
        Self::local(None, TEMPORARY_BORROW_OWNER.to_string())
    }

    /// Whether the two places share memory: one is the other, or holds it.
    fn overlaps(&self, other: &Self) -> bool {
        self.id == other.id
            && self.name == other.name
            && self.path.iter().zip(&other.path).all(|(left, right)| left == right)
            && !self.is_told_apart_by_via(other)
    }

    /// Whether both were reached through the same `&mut`. What each borrows of
    /// it is recorded apart and is more exact than the whole value behind it.
    fn is_told_apart_by_via(&self, other: &Self) -> bool {
        self.via.is_some() && self.via == other.via && self.id != self.via
    }

    /// Whether this is what a reference local points to, not the local: a
    /// borrow of it may outlive the local.
    fn is_referent(&self) -> bool {
        self.id.is_some() && self.id == self.via
    }

    /// The place as it is written, `self.items`.
    fn place(&self) -> String {
        std::iter::once(&self.name).chain(&self.path).map(String::as_str).collect::<Vec<_>>().join(".")
    }

    /// A value that no variable owns and that its statement drops.
    fn is_temporary(&self) -> bool {
        self.id.is_none() && self.is_unnamed()
    }

    /// A temporary, or one that a `for` keeps until it ends.
    fn is_unnamed(&self) -> bool {
        self.name == TEMPORARY_BORROW_OWNER
    }
}

#[derive(Clone, Debug)]
struct BorrowBinding {
    owner: Owner,
    mutable: bool,
    /// Where the borrow was taken, for the "first borrow is here" label.
    created_at: Span,
    /// The last use of the binding that holds the borrow, as a source span.
    /// Zero (start 0) means the holder is never used again, so the borrow is
    /// already dead; `usize::MAX` marks a temporary that stays live through
    /// the expression that created it.
    last_use: Span,
    local_escape: bool,
    field_path: Option<Vec<String>>,
}

/// The borrow stays live through the expression that made it.
impl From<BorrowOrigin> for BorrowBinding {
    fn from(origin: BorrowOrigin) -> Self {
        Self {
            owner: origin.owner,
            mutable: origin.mutable,
            created_at: origin.created_at,
            last_use: forever_span(),
            local_escape: origin.local_escape,
            field_path: origin.field_path,
        }
    }
}

#[derive(Debug, Default)]
struct LoopExits {
    breaks: Vec<OwnershipState>,
    continues: Vec<OwnershipState>,
    /// What the values of its `break`s borrow.
    values: Vec<BorrowOrigin>,
}

#[derive(Clone, Debug)]
struct OwnershipState {
    locals: Rc<Locals>,
    union_bases: Rc<NodeSet>,
    scopes: Vec<HashMap<LocalId, BindingState>>,
    /// Bindings per scope, in declaration order — parallel to `scopes`,
    /// which is unordered. Needed to emit destructor calls in reverse
    /// declaration order (spec.md's RAII drop-order requirement).
    scope_order: Vec<Vec<LocalId>>,
    /// The source span of each scope, parallel to `scopes`, so a "dropped
    /// here" label can point at the end of the owner's scope.
    scope_spans: Vec<Span>,
    reachable: bool,
    current_statement: usize,
    last_uses: Vec<HashMap<LocalId, Span>>,
    temporary_borrows: Vec<BorrowBinding>,
    /// The function values being called, while their arguments run. One may be
    /// called again there, but not moved or assigned.
    called: Vec<BorrowBinding>,
    /// Scope-stack depth (`scopes.len()`) at each enclosing loop's entry, so
    /// `break`/`continue` only drop locals declared inside that loop body.
    loop_boundaries: Vec<usize>,
    /// The states reaching each enclosing loop's `break`s and `continue`s,
    /// parallel to `loop_boundaries`. Shared, so a branch's clone of the
    /// state records into the same loop.
    loop_exits: Vec<Rc<RefCell<LoopExits>>>,
    return_body: Option<NodeId>,
    /// The body is of an `iter fn` whose items don't borrow the generator.
    yields_detached: bool,
    /// Type names that are `Copy` here beyond the built-in ones: derived
    /// user types and the function's `Copy`-bounded generic parameters.
    copy_names: Rc<HashSet<String>>,
    /// The traits each type parameter in scope is bounded by, in order.
    bounds: Rc<HashMap<String, Vec<String>>>,
    /// The closure whose body this is, if any.
    closure: Option<Rc<ClosureFrame>>,
    /// The `scope` calls whose closures this code is in, outermost first.
    open_scopes: Vec<Rc<scopes::OpenScope>>,
    withheld: Rc<lenders::Withheld>,
}

impl OwnershipState {
    fn new(program: &Program, copy_names: Rc<HashSet<String>>, bounds: Rc<HashMap<String, Vec<String>>>) -> Self {
        Self {
            locals: program.locals.clone(),
            union_bases: program.union_bases.clone(),
            copy_names,
            bounds,
            scopes: Vec::new(),
            scope_order: Vec::new(),
            scope_spans: Vec::new(),
            reachable: true,
            current_statement: 0,
            last_uses: Vec::new(),
            temporary_borrows: Vec::new(),
            called: Vec::new(),
            loop_boundaries: Vec::new(),
            loop_exits: Vec::new(),
            return_body: None,
            yields_detached: false,
            closure: None,
            open_scopes: Vec::new(),
            withheld: Rc::default(),
        }
    }
}

impl OwnershipState {
    fn push_scope(&mut self, span: Span) {
        self.scopes.push(HashMap::new());
        self.scope_order.push(Vec::new());
        self.scope_spans.push(span);
    }

    fn pop_scope(&mut self) {
        self.scopes.pop();
        self.scope_order.pop();
        self.scope_spans.pop();
    }

    /// Declares a local that has no name in the source.
    fn define_hidden(&mut self, owner: Owner) {
        if let (Some(id), Some(scope)) = (owner.id, self.scopes.last_mut()) {
            let name = owner.name;
            scope.insert(
                id,
                BindingState {
                    id,
                    name,
                    copy: true,
                    ty: None,
                    moved_at: None,
                    move_count: 0,
                    maybe_kept: false,
                    drop_uses: false,
                    borrows: Vec::new(),
                },
            );
        }
    }

    fn define(&mut self, pattern: &Pat, copy: bool, ty: Option<Ty>) {
        self.define_with_borrows(pattern, copy, ty, Vec::new());
    }

    fn define_with_borrows(&mut self, pattern: &Pat, copy: bool, ty: Option<Ty>, borrows: Vec<BorrowBinding>) {
        let (Some(id), Pat::Ident(name, _) | Pat::Binding { name, .. }) = (self.locals.pat(pattern), pattern) else {
            return;
        };
        self.define_binding(id, name.clone(), copy, ty, borrows);
    }

    /// Adds the owner of what no variable of the program owns.
    fn define_owner(&mut self, owner: Owner) {
        if let Some(id) = owner.id {
            self.define_binding(id, owner.name, false, None, Vec::new());
        }
    }

    fn define_binding(&mut self, id: LocalId, name: String, copy: bool, ty: Option<Ty>, borrows: Vec<BorrowBinding>) {
        if let Some(scope) = self.scopes.last_mut() {
            let binding = BindingState {
                id,
                name,
                copy,
                ty,
                moved_at: None,
                move_count: 0,
                maybe_kept: false,
                drop_uses: false,
                borrows,
            };
            scope.insert(id, binding);
            if let Some(order) = self.scope_order.last_mut() {
                order.push(id);
            }
        }
    }

    fn id(&self, expr: &Expr) -> Option<LocalId> {
        self.locals.expr(expr)
    }

    fn owner(&self, expr: &Expr) -> Owner {
        let name = match expr {
            Expr::Ident(name, _) => name.clone(),
            _ => String::new(),
        };
        Owner::local(self.get(expr).map(|binding| binding.id), name)
    }

    /// The place `expr` is, when it starts from a local.
    fn place(&self, expr: &Expr) -> Option<Owner> {
        let mut owner = self.owner(place_root(expr)?);
        extend_place_path(expr, &self.union_bases, &mut owner.path);
        Some(owner)
    }

    fn binding_by_id(&self, id: Option<LocalId>) -> Option<&BindingState> {
        let id = id?;
        self.scopes.iter().rev().find_map(|scope| scope.get(&id))
    }

    fn binding_by_id_mut(&mut self, id: Option<LocalId>) -> Option<&mut BindingState> {
        let id = id?;
        self.scopes.iter_mut().rev().find_map(|scope| scope.get_mut(&id))
    }

    /// The span of the scope that owns `id`, whose end is where the binding is
    /// dropped.
    fn binding_scope_span(&self, id: Option<LocalId>) -> Option<Span> {
        let id = id?;
        self.scopes
            .iter()
            .enumerate()
            .rev()
            .find(|(_, scope)| scope.contains_key(&id))
            .and_then(|(index, _)| self.scope_spans.get(index).copied())
    }

    fn get(&self, expr: &Expr) -> Option<&BindingState> {
        self.binding_by_id(self.id(expr))
    }

    fn get_mut(&mut self, expr: &Expr) -> Option<&mut BindingState> {
        self.binding_by_id_mut(self.id(expr))
    }
}

/// `owner` holds the generic parameters of the block `function` is declared in,
/// whose bounds hold in it and in no other block of the same type.
fn check_function(
    function: &FnDecl,
    self_ty: Option<&str>,
    owner: &[ast::GenericParam],
    program: &Program,
    reporter: &mut Reporter,
) {
    if function.is_unread {
        return;
    }
    let mut copy_names = program.copy_types.clone();
    copy_names.extend(ast::copy_bounded(&function.generics));
    copy_names.extend(ast::copy_bounded(owner));
    let bounds = owner.iter().chain(&function.generics).map(|param| (param.name.clone(), ast::bound_names(param)));
    let mut state = OwnershipState::new(program, Rc::new(copy_names), Rc::new(bounds.collect()));
    state.yields_detached = function.is_iter && !program.lending.contains(function);
    state.push_scope(function.body.span);
    for param in &function.params {
        if let Pat::Ident(..) = &param.pattern {
            let ty = resolve_self_ty(&param.ty, self_ty);
            state.define(&param.pattern, ty_is_copy(&ty, &state.copy_names), Some(ty));
        }
    }
    state.last_uses.push(HashMap::new());
    for param in &function.params {
        keep_until_drop(&param.pattern, None, after_span(function.body.span), program, &mut state);
    }
    check_lifetime_signature(function, reporter);
    state.withheld = Rc::new(lenders::Withheld::of(function, program));
    if function.return_ty.is_some() {
        state.return_body = function.body.node();
        consume_block(&function.body, program, &mut state, reporter);
    } else {
        check_block(&function.body, program, &mut state, reporter);
    }
}

/// An initializer moves its value into the constant. The bindings of a
/// `comptime` block in it follow the rules of any other local.
fn check_constants(constants: &[ast::ConstDecl], program: &Program, reporter: &mut Reporter) {
    for constant in constants {
        let copy_names = Rc::new(program.copy_types.clone());
        let mut state = OwnershipState::new(program, copy_names, Rc::new(HashMap::new()));
        state.push_scope(constant.span);
        consume_expr(&constant.value, program, &mut state, reporter);
    }
}

fn check_lifetime_signature(function: &FnDecl, reporter: &mut Reporter) {
    let Some(Ty::Borrow { lifetime: None, span, .. }) = &function.return_ty else { return };
    let borrowed_params = function.params.iter().filter(|param| matches!(param.ty, Ty::Borrow { .. })).count();
    // What a method returns follows `self` when it borrows it.
    let follows_self = lenders::has_self(function) && matches!(function.params[0].ty, Ty::Borrow { .. });
    if borrowed_params > 1 && !follows_self {
        reporter.push(Diagnostic::error(
            "PACO-E0603",
            *span,
            format!(
                "ambiguous returned reference lifetime in `{}`; add an explicit `'a` lifetime annotation",
                function.name
            ),
        ));
    }
}

/// A borrow that escapes its owner (`PACO-E0601`), with a label at the place
/// the owner is dropped when one is known.
fn escaped_borrow(name: &str, span: Span, drop_span: Option<Span>) -> Diagnostic {
    let diagnostic = Diagnostic::error("PACO-E0601", span, borrow_outlives_owner_message(name));
    if name == TEMPORARY_BORROW_OWNER {
        return diagnostic;
    }
    match drop_span {
        Some(drop_span) => diagnostic.with_secondary(drop_span, format!("`{name}` is dropped here")),
        None => diagnostic,
    }
}

/// `origin` leaving its owner, which is dropped at `drop_span`.
fn escaped_origin(origin: &BorrowOrigin, span: Span, drop_span: Option<Span>) -> Diagnostic {
    if origin.owner.is_env() {
        return escaped_env(span, origin.created_at);
    }
    escaped_borrow(&origin.owner.name, span, drop_span)
}

fn borrow_outlives_owner_message(name: &str) -> String {
    if name == TEMPORARY_BORROW_OWNER {
        "borrow of temporary value cannot outlive its owner".to_string()
    } else {
        format!("borrow of local `{name}` cannot outlive its owner")
    }
}

fn check_return_borrow_escape(value: &Expr, program: &Program, state: &OwnershipState, reporter: &mut Reporter) {
    if let Some(frame) = &state.closure {
        check_closure_result(frame, value, program, state, reporter);
        return;
    }
    let origins = borrow_origins_from_expr(value, program, state);
    for origin in &origins {
        if origin_is_local(origin, state) {
            let drop_span = state.binding_scope_span(origin.owner.id).map(end_of_span);
            reporter.push(escaped_origin(origin, expr_span(value), drop_span));
            return;
        }
    }
    lenders::check_returned(&origins, value, state, reporter);
}

/// `result?` returns the error, which may hold a borrow of its own.
fn check_returned_error(result: &Expr, program: &Program, state: &OwnershipState, reporter: &mut Reporter) {
    if let Some(paco_types::Type::Enum(_, args)) = program.expr_types.get(result)
        && args.get(1).is_some_and(|error| program.type_holds(error))
    {
        check_return_borrow_escape(result, program, state, reporter);
    }
}

/// Whether `binding` is a reference to something that is not a local here. A
/// borrow stored in a field of what it points to doesn't say where it points.
fn binding_is_reference(binding: &BindingState) -> bool {
    matches!(binding.ty, Some(Ty::Borrow { .. })) && binding.borrows.iter().all(|borrow| borrow.field_path.is_some())
}

fn origin_is_local(origin: &BorrowOrigin, state: &OwnershipState) -> bool {
    origin.local_escape
        || origin.owner.is_temporary()
        || origin.owner.is_reference
        || !origin.owner.is_referent()
            && state.binding_by_id(origin.owner.id).is_some_and(|binding| !binding_is_reference(binding))
}

fn check_scope_end_escapes(scope_span: Span, state: &OwnershipState, reporter: &mut Reporter) {
    let Some((dying_scope, outer_scopes)) = state.scopes.split_last() else {
        return;
    };
    let dying: HashSet<LocalId> = dying_scope.keys().copied().collect();
    if dying.is_empty() {
        return;
    }
    let depth = outer_scopes.len();
    let loop_boundary = state.loop_boundaries.last().copied().filter(|boundary| *boundary <= depth);
    let enclosing_uses = &state.last_uses[..state.last_uses.len().saturating_sub(1)];
    for (index, scope) in outer_scopes.iter().enumerate() {
        let mut holders: Vec<_> = scope.values().collect();
        holders.sort_by(|left, right| left.name.cmp(&right.name));
        for binding in holders {
            let holder = &binding.name;
            let Some(borrow) = binding
                .borrows
                .iter()
                .find(|borrow| !borrow.owner.is_referent() && borrow.owner.id.is_some_and(|id| dying.contains(&id)))
            else {
                continue;
            };
            let used_after = enclosing_uses
                .iter()
                .filter_map(|uses| uses.get(&binding.id))
                .any(|position| position.start() >= scope_span.end())
                && !binding.is_released(usize::MAX);
            let outlives_iteration = loop_boundary.is_some_and(|boundary| index < boundary);
            if used_after || outlives_iteration {
                if borrow.owner.is_env() {
                    reporter.push(escaped_env(borrow.created_at, borrow.created_at));
                    continue;
                }
                reporter.push(stored_past_scope(&borrow.owner, holder, scope_span));
            }
        }
    }
}

/// A borrow of `owner`, which the scope at `scope_span` drops, that a variable
/// outside it keeps.
fn stored_past_scope(owner: &Owner, holder: &str, scope_span: Span) -> Diagnostic {
    if owner.is_unnamed() {
        let message = format!("borrow of temporary value is stored in `{holder}`, which outlives it");
        return Diagnostic::error("PACO-E0602", scope_span, message);
    }
    let name = &owner.name;
    let message = format!(
        "borrow of local `{name}` is stored in `{holder}`, which outlives it; `{name}` is dropped at the end of this scope"
    );
    Diagnostic::error("PACO-E0602", scope_span, message)
        .with_secondary(end_of_span(scope_span), format!("`{name}` is dropped here"))
}

fn place_root(expr: &Expr) -> Option<&Expr> {
    match expr {
        Expr::Ident(..) => Some(expr),
        Expr::Field { base, .. } | Expr::Index { base, .. } => place_root(base),
        Expr::Unary { op: UnaryOp::Deref, expr, .. } => place_root(expr),
        _ => None,
    }
}

/// Appends the fields that lead from the local `expr` starts from to `expr`,
/// up to the first index: which element an index names isn't known, so all
/// that is reached through one counts as the whole collection, and so does a
/// field of one of the `unions`. Returns whether the path leads to `expr`.
fn extend_place_path(expr: &Expr, unions: &NodeSet, path: &mut Vec<String>) -> bool {
    match expr {
        Expr::Field { base, field, .. } => {
            let exact = extend_place_path(base, unions, path) && !unions.contains(base.as_ref());
            if exact {
                path.push(field.clone());
            }
            exact
        }
        Expr::Index { base, .. } => {
            extend_place_path(base, unions, path);
            false
        }
        Expr::Unary { op: UnaryOp::Deref, expr, .. } => extend_place_path(expr, unions, path),
        _ => true,
    }
}

/// Whether a place path reads through an index, which makes moving out of it
/// a move from a collection element rather than from a local.
fn place_has_index(expr: &Expr) -> bool {
    match expr {
        Expr::Index { .. } => true,
        Expr::Field { base, .. } => place_has_index(base),
        Expr::Unary { op: UnaryOp::Deref, expr, .. } => place_has_index(expr),
        _ => false,
    }
}

/// Whether a type declares its own `drop` method, which forbids moving a
/// field out of it (`PACO-E0503`).
fn ty_has_drop(ty: &Ty, program: &Program) -> bool {
    match ty {
        Ty::Path(path, _) | Ty::Generic { path, .. } => {
            let name = path.join("::");
            program.drop_types.contains(&name) || path.last().is_some_and(|last| program.drop_types.contains(last))
        }
        _ => false,
    }
}

/// Whether dropping a value of type `ty` runs a `drop` method that can reach a
/// borrow the value holds. Dropping a generator may: it drops the locals of its
/// body, which its type doesn't show.
fn drop_uses_borrow(ty: &Ty, program: &Program) -> bool {
    match ty {
        Ty::Path(path, _) => program.tasks.borrow().types.drop_reaches_borrow(&path.join("::"), false),
        Ty::Generic { path, args, .. } => {
            let borrowed = args.iter().any(|arg| ty_holds_borrow(arg, program, &mut HashSet::new()));
            program.tasks.borrow().types.drop_reaches_borrow(&path.join("::"), borrowed)
                || args.iter().any(|arg| drop_uses_borrow(arg, program))
        }
        Ty::Tuple(items, _) => items.iter().any(|item| drop_uses_borrow(item, program)),
        Ty::Slice(item, _) => drop_uses_borrow(item, program),
        _ => false,
    }
}

/// Counts the drop of what `pattern` binds, at `end`, as a use of the borrows
/// it holds, when a `drop` method can reach them. `value` is what the pattern
/// takes apart: its type stands in for that of a part whose own is not known.
fn keep_until_drop(pattern: &Pat, value: Option<&Expr>, end: Span, program: &Program, state: &mut OwnershipState) {
    let mut ids = HashSet::new();
    collect_pattern_ids(pattern, &program.locals, &mut ids);
    let whole = value.and_then(|value| type_to_ty(program.expr_types.get(value)?, expr_span(value)));
    let names_whole = matches!(pattern, Pat::Ident(..));
    for id in ids {
        let Some(binding) = state.binding_by_id(Some(id)).filter(|binding| !binding.copy) else { continue };
        let ty =
            if names_whole { whole.as_ref().or(binding.ty.as_ref()) } else { binding.ty.as_ref().or(whole.as_ref()) };
        if !ty.is_some_and(|ty| drop_uses_borrow(ty, program)) {
            continue;
        }
        if let Some(uses) = state.last_uses.last_mut() {
            uses.insert(id, end);
        }
        if let Some(binding) = state.binding_by_id_mut(Some(id)) {
            binding.drop_uses = true;
            binding.borrows.iter_mut().for_each(|borrow| borrow.last_use = end);
        }
    }
}

/// Reports a local whose drop uses a borrow of a local declared after it in the
/// same scope, which is dropped first.
fn check_drop_order(state: &OwnershipState, reporter: &mut Reporter) {
    let (Some(scope), Some(order)) = (state.scopes.last(), state.scope_order.last()) else { return };
    let position = |id: LocalId| order.iter().position(|declared| *declared == id);
    for (index, id) in order.iter().enumerate() {
        let Some(holder) = scope.get(id).filter(|holder| holder.drop_uses && !holder.is_released(usize::MAX)) else {
            continue;
        };
        let dropped_first = holder.borrows.iter().find(|borrow| {
            !borrow.owner.is_referent() && borrow.owner.id.and_then(position).is_some_and(|owner| owner > index)
        });
        let Some(borrow) = dropped_first else { continue };
        let (owner, holder) = (&borrow.owner.name, &holder.name);
        reporter.push(
            Diagnostic::error(
                "PACO-E0602",
                borrow.created_at,
                format!("borrow of local `{owner}` is stored in `{holder}`, which is dropped after it"),
            )
            .with_note(format!(
                "the `drop` of `{holder}` may use the borrow, and locals are dropped last declared first; \
                 declare `{owner}` before `{holder}`"
            )),
        );
    }
}

fn store_borrows(
    place: &Expr,
    origins: &[BorrowOrigin],
    attach_to_root: bool,
    span: Span,
    program: &Program,
    state: &mut OwnershipState,
    reporter: &mut Reporter,
) {
    if origins.is_empty() {
        return;
    }
    let Some(root) = place_root(place) else {
        return;
    };
    let Some(root_binding) = state.get(root) else {
        return;
    };
    let root_id = root_binding.id;
    let holders: Vec<Owner> = if root_binding.borrows.is_empty() {
        vec![state.owner(root)]
    } else {
        // A value that holds borrows takes the new one itself, or passes it on
        // through a `&mut` it holds.
        let by_value = holds_by_value(root_binding);
        let mut owners: Vec<Owner> = root_binding
            .borrows
            .iter()
            .filter(|borrow| !by_value || borrow.mutable)
            .map(|borrow| borrow.owner.clone())
            .collect();
        let mut seen = HashSet::new();
        owners.retain(|owner| seen.insert(owner.id));
        if by_value {
            owners.push(state.owner(root));
        }
        owners
    };
    for holder in holders {
        if holder.is_temporary() {
            continue;
        }
        let holding = state.binding_by_id(holder.id);
        // What a `&mut` in the root points to takes only what it has room for.
        if holder.id != Some(root_id) && holding.is_some_and(|holding| is_full(&holder, holding, program)) {
            continue;
        }
        let external = holding.is_none_or(binding_is_reference);
        for origin in origins {
            // The same `&mut` variable, which the root already keeps: using it
            // again was reported.
            if origin.owner.is_referent() && origin.owner == holder && holder.id != Some(root_id) {
                continue;
            }
            if external
                && origin.owner.id.is_some()
                && origin.owner.id == holder.id
                && !behind_shared_borrow(&origin.owner, program, state)
            {
                reporter.push(stored_in_itself(origin, &holder.name, span));
                return;
            }
            let escapes = if external {
                origin_is_local(origin, state)
            } else {
                origin.local_escape || origin.owner.is_temporary()
            };
            if escapes {
                if origin.owner.is_env() {
                    reporter.push(escaped_env(origin.created_at, origin.created_at));
                    return;
                }
                let holder = &holder.name;
                let diagnostic = Diagnostic::error(
                    "PACO-E0602",
                    span,
                    if origin.owner.is_unnamed() {
                        format!("borrow of temporary value is stored in `{holder}`, which outlives it")
                    } else {
                        format!("borrow of local `{}` is stored in `{holder}`, which outlives it", origin.owner.name)
                    },
                );
                reporter.push(if origin.owner.is_unnamed() {
                    diagnostic
                } else {
                    match state.binding_scope_span(origin.owner.id) {
                        Some(owner_scope) => diagnostic.with_secondary(
                            end_of_span(owner_scope),
                            format!("`{}` is dropped here", origin.owner.name),
                        ),
                        None => diagnostic,
                    }
                });
                return;
            }
        }
        if external || (holder.id == Some(root_id) && !attach_to_root) {
            continue;
        }
        let last_use = holder.id.map_or_else(|| Span::new_root(0, 0), |id| last_use_of(id, state));
        if let Some(binding) = state.binding_by_id_mut(holder.id) {
            binding.borrows.extend(origins.iter().map(|origin| BorrowBinding {
                owner: origin.owner.clone(),
                mutable: origin.mutable,
                created_at: origin.created_at,
                last_use,
                local_escape: false,
                field_path: None,
            }));
        }
    }
}

/// Whether what a `&mut` to `owner` changes, the local `binding`, can't hold a
/// borrow.
fn is_full(owner: &Owner, binding: &BindingState, program: &Program) -> bool {
    binding.ty.as_ref().is_some_and(|ty| match ty {
        Ty::Borrow { ty, .. } if !owner.is_reference => has_no_room(ty, program),
        // The reference itself may be pointed at something else.
        ty => has_no_room(ty, program),
    })
}

/// Whether a `ty` can't hold a borrow. A type that leaves out an argument, as
/// that of `(Vec::new(), 1)` does, doesn't say.
fn has_no_room(ty: &Ty, program: &Program) -> bool {
    !ty_may_hold_borrow_or_generic(ty, program)
        && !ty_reaches(ty, program, &|ty| matches!(ty, Ty::Infer(_)) || omits_arguments(ty, program))
}

/// Whether `owner` is reached through a field that is a shared borrow, so that
/// what is borrowed belongs to someone else.
fn behind_shared_borrow(owner: &Owner, program: &Program, state: &OwnershipState) -> bool {
    let mut ty = state.binding_by_id(owner.id).and_then(|binding| binding.ty.clone());
    owner.path.iter().any(|field| {
        ty = ty.as_ref().and_then(|ty| field_ty_from_type(ty, field, program));
        matches!(ty, Some(Ty::Borrow { mutable: false, .. }))
    })
}

/// A borrow of a part of what a reference points to, stored in that same
/// value: the caller would go on using it without knowing it is borrowed.
fn stored_in_itself(origin: &BorrowOrigin, holder: &str, span: Span) -> Diagnostic {
    let place = origin.owner.place();
    Diagnostic::error("PACO-E0602", span, format!("borrow of `{place}` is stored in `{holder}`, which it is a part of"))
        .with_secondary(origin.created_at, "borrowed here")
        .with_note(format!(
            "whoever uses `{holder}` next could change `{place}` under the borrow; store an index or an owned value"
        ))
}

/// A call may store one argument in another: passed a `&mut H` where `H` can
/// hold a borrow, every other argument's borrows count as held by the `H`
/// from the call on.
fn store_argument_borrows(
    args: &[Expr],
    params: &[Ty],
    program: &Program,
    state: &mut OwnershipState,
    reporter: &mut Reporter,
) {
    for (index, (holder, param)) in args.iter().zip(params).enumerate() {
        let Ty::Borrow { mutable: true, ty: declared, .. } = param else { continue };
        let place = match holder {
            Expr::Borrow { mutable: true, expr, .. } => expr.as_ref(),
            other => other,
        };
        let held = argument_ty(place, program, state).map(without_borrow);
        if !ty_may_hold_borrow(declared, program) && !held.as_ref().is_some_and(|ty| ty_may_hold_borrow(ty, program)) {
            continue;
        }
        let holder_ty = held.as_ref().unwrap_or(declared);
        let origins: Vec<BorrowOrigin> = args
            .iter()
            .enumerate()
            .filter(|(other, _)| *other != index)
            .filter(|(_, arg)| program.has_room_for(holder_ty, argument_ty(arg, program, state).as_ref()))
            .flat_map(|(_, arg)| kept_origins(arg, program, state))
            .collect();
        store_borrows(place, &origins, true, expr_span(holder), program, state, reporter);
    }
}

/// The type of an argument, or of the place it is a borrow of.
fn argument_ty(arg: &Expr, program: &Program, state: &OwnershipState) -> Option<Ty> {
    let checked = || type_to_ty(program.expr_types.get(arg)?, expr_span(arg));
    let Some(ty) = expr_ty(arg, program, state) else { return checked() };
    // `&Vec::new()` doesn't say what the `Vec` holds.
    if omits_arguments(&without_borrow(ty.clone()), program) { checked().or(Some(ty)) } else { Some(ty) }
}

fn without_borrow(ty: Ty) -> Ty {
    if let Ty::Borrow { ty, .. } = ty { *ty } else { ty }
}

fn ty_may_hold_borrow(ty: &Ty, program: &Program) -> bool {
    ty_reaches(ty, program, &|ty| {
        matches!(ty, Ty::Borrow { .. } | Ty::Fn { extern_abi: None, is_move: false, .. })
            || ty_is_generator(ty, program)
    })
}

fn ty_is_generator(ty: &Ty, program: &Program) -> bool {
    matches!(ty, Ty::Path(path, _) | Ty::Generic { path, .. } if names_generator(&path.join("::"), program))
}

/// Whether `name` is the built-in generator, and not a type of the program.
fn names_generator(name: &str, program: &Program) -> bool {
    paco_types::is_generator(name) && !program.type_params.contains_key(name)
}

fn ty_may_hold_mutable_borrow(ty: &Ty, program: &Program) -> bool {
    ty_reaches(ty, program, &|ty| matches!(ty, Ty::Borrow { mutable: true, .. }))
}

/// Whether `ty`, or anything a value of it stores inline or on the heap,
/// satisfies `holds`.
fn ty_reaches(ty: &Ty, program: &Program, holds: &dyn Fn(&Ty) -> bool) -> bool {
    struct Walk<'a> {
        program: &'a Program,
        holds: &'a dyn Fn(&Ty) -> bool,
        seen: HashSet<String>,
    }
    impl Walk<'_> {
        fn ty(&mut self, ty: &Ty, own_params: &[String]) -> bool {
            if (self.holds)(ty) {
                return true;
            }
            match ty {
                Ty::Tuple(items, _) => items.iter().any(|item| self.ty(item, own_params)),
                Ty::Slice(item, _) => self.ty(item, own_params),
                Ty::Array(args, _) => self.ty(&args[0], own_params),
                Ty::Generic { path, args, .. } => args.iter().any(|arg| self.ty(arg, own_params)) || self.named(path),
                Ty::Path(path, _) => !(path.len() == 1 && own_params.contains(&path[0])) && self.named(path),
                _ => false,
            }
        }

        fn named(&mut self, path: &[String]) -> bool {
            let name = path.join("::");
            let program = self.program;
            let Some(params) = program.type_params.get(&name) else {
                return false;
            };
            if !self.seen.insert(name.clone()) {
                return false;
            }
            program
                .fields
                .iter()
                .filter(|((owner, _), _)| *owner == name)
                .map(|(_, ty)| ty)
                .chain(program.variants.iter().filter(|((owner, _), _)| *owner == name).flat_map(|(_, tys)| tys))
                .any(|ty| self.ty(ty, params))
        }
    }
    Walk { program, holds, seen: HashSet::new() }.ty(ty, &[])
}

fn ty_may_hold_borrow_or_generic(ty: &Ty, program: &Program) -> bool {
    names_parameter(ty, program) || ty_may_hold_borrow(ty, program)
}

fn names_parameter(ty: &Ty, program: &Program) -> bool {
    matches!(ty, Ty::Path(path, _) if path.len() == 1
        && !program.type_params.contains_key(&path[0])
        && path[0].starts_with(char::is_uppercase))
}

fn is_variant_constructor(name: &str, program: &Program) -> bool {
    !program.functions.contains_key(name) && program.variants.keys().any(|(_, variant)| variant == name)
}

fn bind_pattern_origins(pattern: &Pat, origins: &[BorrowOrigin], program: &Program, state: &mut OwnershipState) {
    if origins.is_empty() {
        return;
    }
    let mut ids = HashSet::new();
    collect_pattern_ids(pattern, &program.locals, &mut ids);
    for id in ids {
        let last_use =
            state.last_uses.last().and_then(|uses| uses.get(&id).copied()).unwrap_or_else(|| Span::new_root(0, 0));
        if let Some(binding) = state.binding_by_id_mut(Some(id))
            && binding.ty.as_ref().is_none_or(|ty| ty_may_hold_borrow_or_generic(ty, program))
        {
            binding.borrows = origins
                .iter()
                .map(|origin| BorrowBinding {
                    owner: origin.owner.clone(),
                    mutable: origin.mutable,
                    created_at: origin.created_at,
                    last_use,
                    local_escape: origin.local_escape,
                    field_path: None,
                })
                .collect();
        }
    }
}

fn check_block(block: &Block, program: &Program, state: &mut OwnershipState, reporter: &mut Reporter) {
    check_block_with(block, check_expr, program, state, reporter);
}

/// Checks a block, its tail with `check_tail`: `check_expr` when the value is
/// read, `consume_expr` when it moves.
fn check_block_with(
    block: &Block,
    check_tail: fn(&Expr, &Program, &mut OwnershipState, &mut Reporter),
    program: &Program,
    state: &mut OwnershipState,
    reporter: &mut Reporter,
) {
    state.push_scope(block.span);
    let last_uses = block_last_uses(block, &program.locals);
    state.last_uses.push(last_uses.clone());
    for statement in &block.stmts {
        state.current_statement = statement_position(statement);
        if !state.reachable {
            break;
        }
        match statement {
            Stmt::Let(statement) => {
                if let Some(value) = &statement.value {
                    declare_envs(value, program, state);
                }
                check_let(statement, &last_uses, program, state, reporter);
                let end = end_of_span(block.span);
                keep_until_drop(&statement.pattern, statement.value.as_ref(), end, program, state);
            }
            Stmt::Expr(expr) => {
                declare_envs(expr, program, state);
                check_discarded_expr(expr, program, state, reporter);
            }
            Stmt::Item(_) => {}
        }
    }
    if state.reachable
        && let Some(tail) = &block.tail
    {
        state.current_statement = expr_span(tail).start();
        declare_envs(tail, program, state);
        check_tail(tail, program, state, reporter);
        if state.return_body.is_some() && state.return_body == block.node() {
            check_return_borrow_escape(tail, program, state, reporter);
        }
    }
    let origins = block.tail.as_deref().filter(|_| state.reachable).map(|tail| {
        let mut origins = borrow_origins_from_expr(tail, program, state);
        let ending = state.scopes.last().expect("check_block pushed this scope");
        for origin in &mut origins {
            origin.local_escape |= !origin.owner.is_temporary()
                && !origin.owner.is_referent()
                && origin.owner.id.is_some_and(|id| ending.contains_key(&id));
        }
        origins
    });
    program.block_origins.borrow_mut().insert(block, origins.unwrap_or_default());
    if state.reachable {
        check_scope_end_escapes(block.span, state, reporter);
        check_drop_order(state, reporter);
        let drops = droppable_locals_from_scope(
            state.scopes.last().expect("check_block pushed this scope"),
            state.scope_order.last().expect("check_block pushed this scope"),
        );
        if !drops.is_empty() {
            program.drops.borrow_mut().insert(block, drops);
        }
    }
    state.last_uses.pop();
    state.pop_scope();
}

fn check_yield(item: &Expr, program: &Program, state: &mut OwnershipState, reporter: &mut Reporter) {
    consume_expr(item, program, state, reporter);
    // The item outlives this call of `next`, and maybe the generator.
    if state.yields_detached {
        check_return_borrow_escape(item, program, state, reporter);
    }
}

fn check_expr(expr: &Expr, program: &Program, state: &mut OwnershipState, reporter: &mut Reporter) {
    match expr {
        Expr::Literal(_, _) => {}
        Expr::Ident(..) => {
            check_ident_use(expr, state, reporter);
            check_read_while_mutably_borrowed(expr, state, reporter);
        }
        Expr::Block(block) | Expr::Unsafe(block, _) => check_block(block, program, state, reporter),
        Expr::If { condition, then_branch, else_branch, .. } => {
            check_if(condition, then_branch, else_branch.as_deref(), program, state, reporter)
        }
        Expr::Loop { body, span } => check_loop_body(*span, body, None, program, state, reporter),
        Expr::While { condition, body, span } => check_while(condition, body, *span, program, state, reporter),
        Expr::Match { scrutinee, arms, .. } => check_match(scrutinee, arms, program, state, reporter),
        Expr::Call { callee, args, .. } if program.calls_value(expr) => {
            check_method_call(callee, ast::CALL_METHOD, args, program, state, reporter)
        }
        Expr::Call { callee, args, .. } => {
            check_channel_crossing(expr, program, reporter);
            check_call(callee, args, program, state, reporter);
            if matches!(callee.as_ref(), Expr::Ident(name, _) if (name == "panic" || name == "todo") && !program.functions.contains_key(name))
                && state.get(callee).is_none()
            {
                state.reachable = false;
            }
        }
        Expr::MethodCall { receiver, method, args, .. } => {
            check_method_call(receiver, method, args, program, state, reporter)
        }
        Expr::AssociatedCall { ty, function, args, .. } => {
            check_associated_call(ty, function, args, program, state, reporter)
        }
        Expr::Binary { op, left, right, .. }
            if let Some(method) =
                operator_method(*op).or_else(|| ordering_method(*op)).or_else(|| equality_method(*op))
                && method_signature(left, method, program, state).is_some() =>
        {
            check_method_call(left, method, std::slice::from_ref(right.as_ref()), program, state, reporter);
        }
        Expr::Binary { left, right, .. } => check_operands(left, right, program, state, reporter),
        Expr::Unary { expr, .. } | Expr::Cast { expr, .. } => check_expr(expr, program, state, reporter),
        Expr::Assign { target, value, op, span } => {
            check_assign(target, value, op.is_some(), *span, program, state, reporter)
        }
        Expr::Field { base, .. } => match root_place_name(base) {
            Some(root) => {
                check_ident_use(root, state, reporter);
                check_read_while_mutably_borrowed(expr, state, reporter);
            }
            None => check_expr(base, program, state, reporter),
        },
        Expr::Index { base, index, .. } => {
            check_expr(base, program, state, reporter);
            for index_expr in index {
                check_expr(index_expr, program, state, reporter);
            }
        }
        Expr::Return(value, _) => check_return(expr, value.as_deref(), program, state, reporter),
        Expr::Break(value, _) => {
            if let Some(value) = value {
                check_break_value(value, program, state, reporter);
                consume_expr(value, program, state, reporter);
            }
            leave_loop_body(expr, program, state, |exits| &mut exits.breaks);
        }
        Expr::Continue(_) => leave_loop_body(expr, program, state, |exits| &mut exits.continues),
        Expr::Spawn { expr, span } => check_spawn(expr, *span, program, state, reporter),
        Expr::Closure { .. } => check_closure(expr, program, state, reporter),
        Expr::Comptime { expr, .. } | Expr::Splice(expr, _) => check_expr(expr, program, state, reporter),
        // `quote { .. }`'s own template (`phase-9-comptime` Decision 7) is
        // not ordinary code — only each splice point's own inner
        // expression is a real reference to the enclosing scope, same
        // reasoning as `paco-resolve`'s/`paco-types`' own quote handling.
        Expr::Quote(body, _) => check_quote_splices(body, program, state, reporter),
        Expr::Borrow { mutable, expr, span } => {
            for borrow in temporary_borrow_bindings(*mutable, expr, *span, state) {
                check_borrow_conflict(*span, &borrow, state, reporter);
            }
            check_reborrow_conflict(expr, *mutable, *span, state, reporter);
            check_expr(expr, program, state, reporter);
        }
        Expr::Select { arms, default, .. } => {
            check_select(arms, default.as_ref(), check_expr, program, state, reporter)
        }
        Expr::Yield(expr, _) => check_yield(expr, program, state, reporter),
        Expr::Try { expr: inner_expr, .. } => {
            check_returned_error(inner_expr, program, state, reporter);
            consume_expr(inner_expr, program, state, reporter);
            if let Some(frame) = state.closure.clone() {
                check_closure_stores(&frame, state, reporter);
            }
            record_drops_at_control_transfer(expr, program, state, function_depth(state));
        }
        Expr::StructLiteral { fields, .. } => {
            for (_, value) in fields {
                consume_expr(value, program, state, reporter);
            }
        }
        Expr::Tuple(items, _) | Expr::Array(items, _) => {
            for item in items {
                consume_expr(item, program, state, reporter);
            }
        }
        Expr::ArrayRepeat { value, .. } => consume_expr(value, program, state, reporter),
    }
}

fn check_operands(left: &Expr, right: &Expr, program: &Program, state: &mut OwnershipState, reporter: &mut Reporter) {
    check_expr(left, program, state, reporter);
    // A left operand that does not copy (a string) is read in place once the
    // right one has run, so it stays borrowed until then.
    let held = if typed_copy(left, program, state) == Some(false) { held_place(left, state) } else { None };
    check_expr_with_temporary_borrows(right, held.as_slice(), program, state, reporter);
}

fn check_while(
    condition: &Expr,
    body: &Block,
    span: Span,
    program: &Program,
    state: &mut OwnershipState,
    reporter: &mut Reporter,
) {
    check_condition(condition, span, program, state, reporter);
    check_loop_body(span, body, Some(condition), program, state, reporter);
}

fn check_condition(
    condition: &Expr,
    span: Span,
    program: &Program,
    state: &mut OwnershipState,
    reporter: &mut Reporter,
) {
    // A closure in the condition is a new one each time it runs.
    state.push_scope(expr_span(condition));
    declare_envs(condition, program, state);
    check_expr(condition, program, state, reporter);
    check_scope_end_escapes(span, state, reporter);
    state.pop_scope();
}

fn check_return(
    expr: &Expr,
    value: Option<&Expr>,
    program: &Program,
    state: &mut OwnershipState,
    reporter: &mut Reporter,
) {
    if let Some(value) = value {
        consume_expr(value, program, state, reporter);
        check_return_borrow_escape(value, program, state, reporter);
    }
    if let Some(frame) = state.closure.clone() {
        check_closure_stores(&frame, state, reporter);
    }
    record_drops_at_control_transfer(expr, program, state, function_depth(state));
    state.reachable = false;
}

fn check_if(
    condition: &Expr,
    then_branch: &Block,
    else_branch: Option<&Expr>,
    program: &Program,
    state: &mut OwnershipState,
    reporter: &mut Reporter,
) {
    check_expr(condition, program, state, reporter);
    let before = state.clone();
    let mut then_state = before.clone();
    check_block(then_branch, program, &mut then_state, reporter);
    let mut else_state = before.clone();
    if let Some(else_branch) = else_branch {
        check_expr(else_branch, program, &mut else_state, reporter);
    }
    merge_branch_states(&before, &then_state, &else_state, state);
}

fn check_associated_call(
    ty: &Ty,
    function: &str,
    args: &[Expr],
    program: &Program,
    state: &mut OwnershipState,
    reporter: &mut Reporter,
) {
    if let Some((receiver, args)) = program.trait_path_receiver(ty, args) {
        return check_method_call(receiver, function, args, program, state, reporter);
    }
    let temporaries = check_argument_temporary_borrow_conflicts(args, program, state, reporter);
    if type_name(ty).is_some_and(|name| program.test_asserts.contains(&format!("{name}::{function}"))) {
        for arg in args {
            check_expr_with_temporary_borrows(arg, &temporaries, program, state, reporter);
        }
        return;
    }
    let params = associated_function_params(ty, function, program);
    for (index, arg) in args.iter().enumerate() {
        match params.and_then(|params| params.get(index)) {
            // A variant's payload is stored, so a `&mut` moves into it.
            None => consume_expr_with_temporary_borrows(arg, &temporaries, program, state, reporter),
            param => check_argument(arg, param, &temporaries, program, state, reporter),
        }
    }
    if let Some(params) = params {
        store_argument_borrows(args, params, program, state, reporter);
    }
    if function == "new"
        && let Some(cell) = type_name(ty).filter(|name| paco_types::is_mutable_cell(name))
        && !program.fields.keys().any(|(owner, _)| *owner == cell)
        && let [value] = args
    {
        check_cell_content(&cell, value, program, reporter);
    }
}

fn check_assign(
    target: &Expr,
    value: &Expr,
    compound: bool,
    span: Span,
    program: &Program,
    state: &mut OwnershipState,
    reporter: &mut Reporter,
) {
    // `self = value` writes what a `&mut self` points to, as `*reference = value` does.
    let through_self = state
        .get(target)
        .is_some_and(|binding| binding.name == "self" && matches!(binding.ty, Some(Ty::Borrow { .. })));
    let mut assigned_borrows = target_identifier(target)
        .map(|target| borrow_bindings_for_name(value, current_last_use(target, state), program, state));
    let mut stored = match target {
        Expr::Ident(..) if !through_self => Vec::new(),
        _ => borrow_origins_from_expr(value, program, state),
    };
    let attach_to_root = !matches!(target, Expr::Field { .. });
    // The call that gives the place runs before `value`, and its borrow lasts until the store.
    let held = place_source(target).map_or_else(Vec::new, |source| temporary_borrows_for_expr(source, program, state));
    let held_from = state.temporary_borrows.len();
    let native = |op: paco_syntax::ast::BinaryOp, left: &Expr| {
        operator_method(op).is_none_or(|method| method_signature(left, method, program, state).is_none())
    };
    match value {
        // A place that a call gives, `*map.get_or_insert(key, 0) op= value`, is evaluated once, before `value`.
        Expr::Binary { op, left, right, .. } if compound && root_place_name(target).is_none() => {
            let native = native(*op, left);
            check_assignment_while_borrowed(target, span, state, reporter);
            check_expr(target, program, state, reporter);
            push_temporary_borrows_except(state, &held, &[]);
            if native {
                check_expr(right, program, state, reporter);
            } else {
                consume_expr(right, program, state, reporter);
            }
            state.temporary_borrows.truncate(held_from);
            store_borrows(target, &stored, attach_to_root, span, program, state, reporter);
            return;
        }
        // `place op= value` reads the place only after `value` has run.
        Expr::Binary { op, left, right, .. } if compound && native(*op, left) => {
            check_expr(right, program, state, reporter);
            // The assignment itself reports a conflict with a borrow.
            if let Some(root) = root_place_name(left) {
                check_ident_use(root, state, reporter);
            }
        }
        _ => {
            push_temporary_borrows_except(state, &held, &[]);
            consume_expr(value, program, state, reporter);
            state.temporary_borrows.truncate(held_from);
        }
    }
    // What the statements of a block in `value` gave its result is known only now.
    if !matches!(target, Expr::Ident(..)) || through_self {
        for origin in borrow_origins_from_expr(value, program, state) {
            if !stored.iter().any(|known| {
                known.owner == origin.owner
                    && known.mutable == origin.mutable
                    && known.created_at == origin.created_at
                    && known.field_path == origin.field_path
            }) {
                stored.push(origin);
            }
        }
    }
    if let (Some(target), Some(borrows)) = (target_identifier(target), &mut assigned_borrows) {
        for borrow in borrow_bindings_for_name(value, current_last_use(target, state), program, state) {
            if !holds_borrow(borrows, &borrow) {
                borrows.push(borrow);
            }
        }
    }
    // Only now does the place keep what `value` borrows.
    store_borrows(target, &stored, attach_to_root, span, program, state, reporter);
    match target {
        Expr::Ident(_, span) if !through_self => {
            check_assignment_while_borrowed(target, *span, state, reporter);
            if assigned_borrows.iter().flatten().any(|borrow| borrow.owner.is_temporary()) {
                reporter.push(escaped_borrow(TEMPORARY_BORROW_OWNER, *span, None));
            }
            if let Some(binding) = state.get_mut(target) {
                binding.moved_at = None;
                binding.maybe_kept = false;
                // What it borrowed through its old value, it now holds.
                let id = Some(binding.id);
                binding.borrows = assigned_borrows.unwrap_or_default();
                let reference = matches!(binding.ty, Some(Ty::Borrow { .. }));
                binding.borrows.retain(|borrow| borrow.owner.id != id || !(reference || borrow.owner.is_referent()));
            }
        }
        Expr::Field { .. } => {
            if let Some(root) = root_place_name(target) {
                check_assignment_while_borrowed(target, span, state, reporter);
                if let Some(field_path) = place_field_path(target) {
                    let last_use = current_last_use(root, state);
                    let field_borrows = borrow_bindings_for_name(value, last_use, program, state)
                        .into_iter()
                        .map(|borrow| prefix_borrow_field_path(borrow, &field_path))
                        .collect::<Vec<_>>();
                    if let Some(binding) = state.get_mut(root) {
                        binding.borrows.retain(|borrow| !borrow_field_path_starts_with(borrow, &field_path));
                        binding.borrows.extend(field_borrows);
                    }
                }
            }
            check_expr(target, program, state, reporter);
        }
        _ => {
            check_assignment_while_borrowed(target, span, state, reporter);
            check_expr(target, program, state, reporter);
        }
    }
}

fn check_spawn(expr: &Expr, span: Span, program: &Program, state: &mut OwnershipState, reporter: &mut Reporter) {
    check_result_crossing(expr, span, program, reporter);
    let method_call = match expr {
        Expr::MethodCall { receiver, method, args, .. } => Some((receiver, method.as_str(), args)),
        Expr::Call { callee, args, .. } if program.calls_value(expr) => Some((callee, ast::CALL_METHOD, args)),
        _ => None,
    };
    if let (Expr::Call { callee, args, .. }, None) = (expr, method_call) {
        // `spawn f(a1, ..., an)` evaluates like an ordinary call: an
        // argument moves only if calling `f` ordinarily would move
        // it, so a local an argument merely reads (`m` borrowed by
        // `.clone()`'s `&self`) is not also force-moved. The callee
        // is the one exception -- when it names a local value (a
        // stored closure) rather than a function or type item, the
        // value must move into the task, since unlike an ordinary
        // call (which only borrows it for that one invocation) the
        // task outlives this call and needs to own it.
        for arg in args {
            check_value_crossing(arg, span, program, state, reporter);
        }
        match callee.as_ref() {
            Expr::Closure { .. } => check_value_crossing(callee, span, program, state, reporter),
            Expr::Ident(..) if state.get(callee).is_none() => {}
            callee => check_value_crossing(callee, span, program, state, reporter),
        }
        if matches!(callee.as_ref(), Expr::Ident(..)) && state.get(callee).is_some() {
            consume_expr(callee, program, state, reporter);
        } else {
            check_expr(callee, program, state, reporter);
        }
        let temporaries = check_argument_temporary_borrow_conflicts(args, program, state, reporter);
        let signature = match callee.as_ref() {
            Expr::Ident(name, _) => program.functions.get(name),
            _ => None,
        };
        for (index, arg) in args.iter().enumerate() {
            if signature
                .and_then(|signature| signature.params.get(index))
                .is_some_and(|ty| ty_is_copy(ty, &state.copy_names))
            {
                check_expr_with_temporary_borrows(arg, &temporaries, program, state, reporter);
            } else {
                consume_expr_with_temporary_borrows(arg, &temporaries, program, state, reporter);
            }
        }
        return;
    }
    if let Some((receiver, method, args)) = method_call {
        // `spawn recv.m(args)` evaluates `recv` and `args` here, like an
        // ordinary method call, so the `a` of an `a.clone()` argument stays
        // with the spawner. The receiver's value then moves into the task
        // even when `m` takes `&self`: the task outlives this call, so it
        // owns what `m` borrows, as it owns a stored closure in `spawn f()`.
        check_value_crossing(receiver, span, program, state, reporter);
        for arg in args {
            check_value_crossing(arg, span, program, state, reporter);
        }
        let signature = method_signature(receiver, method, program, state);
        let temporaries = check_argument_temporary_borrow_conflicts(args, program, state, reporter);
        consume_expr_with_temporary_borrows(receiver, &temporaries, program, state, reporter);
        check_method_arguments(args, signature, &temporaries, program, state, reporter);
        return;
    }
    check_captures_crossing(expr, span, program, state, reporter);
    consume_expr(expr, program, state, reporter);
    let mut uses = HashMap::new();
    collect_expr_uses(expr, &program.locals, &mut uses);
    let mut captures: Vec<LocalId> = uses
        .into_keys()
        .filter(|id| state.binding_by_id(Some(*id)).is_some_and(|binding| !binding.copy && binding.moved_at.is_none()))
        .collect();
    captures.sort_by_key(|id| state.binding_by_id(Some(*id)).map(|binding| binding.name.clone()));
    for id in captures {
        consume_local(id, span, state, reporter);
    }
}

/// Checks a `select`: what the arms wait for runs in order, then one arm's
/// body does (spec §8). `check_tail` is `consume_expr` when the value moves.
fn check_select(
    arms: &[SelectArm],
    default: Option<&Block>,
    check_tail: fn(&Expr, &Program, &mut OwnershipState, &mut Reporter),
    program: &Program,
    state: &mut OwnershipState,
    reporter: &mut Reporter,
) {
    let held_before = state.temporary_borrows.len();
    for arm in arms {
        check_select_operation(arm, program, state, reporter);
    }
    state.temporary_borrows.truncate(held_before);

    let before = state.clone();
    let mut branches = Vec::new();
    for arm in arms {
        let mut arm_state = before.clone();
        check_select_arm(arm, check_tail, program, &mut arm_state, reporter);
        branches.push(arm_state);
    }
    if let Some(default) = default {
        let mut default_state = before.clone();
        check_block_with(default, check_tail, program, &mut default_state, reporter);
        branches.push(default_state);
    }
    merge_many_branch_states(&before, &branches, state);
}

/// Checks what one arm evaluates before the `select` waits. The channel, and a
/// variable offered to it, stay borrowed until every arm is ready: the runtime
/// reads them when it picks one.
fn check_select_operation(arm: &SelectArm, program: &Program, state: &mut OwnershipState, reporter: &mut Reporter) {
    let channel = match arm.waits_for() {
        Some(SelectOperation::Send { sender, value }) if offers_variable(value, program, state) => {
            tasks::check_sent_value(value, program, state, reporter);
            check_expr(sender, program, state, reporter);
            check_expr(value, program, state, reporter);
            hold_until_chosen(value, state, reporter);
            sender
        }
        Some(SelectOperation::Send { sender: channel, .. } | SelectOperation::Recv { receiver: channel }) => {
            check_expr(&arm.operation, program, state, reporter);
            channel
        }
        Some(SelectOperation::Timeout { limit }) => return check_expr(limit, program, state, reporter),
        None => return check_expr(&arm.operation, program, state, reporter),
    };
    hold_until_chosen(channel, state, reporter);
}

fn hold_until_chosen(place: &Expr, state: &mut OwnershipState, reporter: &mut Reporter) {
    if let Some(borrow) = held_place(place, state) {
        check_borrow_conflict(expr_span(place), &borrow, state, reporter);
        state.temporary_borrows.push(borrow);
    }
}

/// Whether a `select`'s `send` arm offers the variable `value` itself, which
/// moves only if the arm runs. Any other value is computed, and so moved into
/// the `select`, before it waits. `lower_select_value` in `paco-mir` draws the
/// same line.
fn offers_variable(value: &Expr, program: &Program, state: &OwnershipState) -> bool {
    let own_scopes = &state.scopes[function_depth(state)..];
    matches!(value, Expr::Ident(..))
        && !program.coerced.contains(value)
        && !program.opens_owned_box(value)
        && state.id(value).is_some_and(|id| {
            own_scopes.iter().rev().find_map(|scope| scope.get(&id)).is_some_and(|binding| !binding.copy)
        })
}

/// Checks the arm that runs: the value it offered moves, and its `Result` is
/// bound for its body.
fn check_select_arm(
    arm: &SelectArm,
    check_tail: fn(&Expr, &Program, &mut OwnershipState, &mut Reporter),
    program: &Program,
    state: &mut OwnershipState,
    reporter: &mut Reporter,
) {
    if let Some(SelectOperation::Send { value, .. }) = arm.waits_for()
        && offers_variable(value, program, state)
        && state.get(value).is_some_and(|binding| binding.moved_at.is_none())
    {
        consume_expr(value, program, state, reporter);
    }
    state.push_scope(arm.body.span);
    let mut uses = HashMap::new();
    collect_block_uses(&arm.body, &program.locals, &mut uses);
    state.last_uses.push(uses.clone());
    if let Some(binding) = &arm.binding {
        let ty = expr_ty(&arm.operation, program, state);
        let copy = expr_is_copy(&arm.operation, program, state);
        let borrows = borrow_bindings(Some(&arm.operation), binding, &uses, program, state);
        define_pattern_for_origin(binding, copy, ty, borrows, program, state);
        keep_until_drop(binding, Some(&arm.operation), after_span(arm.body.span), program, state);
    }
    check_block_with(&arm.body, check_tail, program, state, reporter);
    if state.reachable {
        check_scope_end_escapes(arm.body.span, state, reporter);
    }
    state.last_uses.pop();
    state.pop_scope();
}

/// The owned, droppable (non-`Copy`, not-moved) locals of `scope`, in
/// reverse declaration order per `order`.
fn droppable_locals_from_scope(scope: &HashMap<LocalId, BindingState>, order: &[LocalId]) -> Vec<LocalId> {
    order
        .iter()
        .rev()
        .filter(|id| scope.get(id).is_some_and(|binding| !binding.copy && binding.moved_at.is_none()))
        .copied()
        .collect()
}

/// The owned, droppable locals live across every scope from `boundary`
/// (inclusive) to the top of the stack, innermost scope first, each scope's
/// own locals in reverse declaration order. Used for `return` (`boundary =
/// 0`, the whole function) and `break`/`continue` (`boundary` = the
/// enclosing loop's entry depth).
fn droppable_locals_up_to(state: &OwnershipState, boundary: usize) -> Vec<LocalId> {
    let mut result = Vec::new();
    for index in (boundary..state.scopes.len()).rev() {
        result.extend(droppable_locals_from_scope(&state.scopes[index], &state.scope_order[index]));
    }
    result
}

/// The scope depth at which the innermost closure or function body starts.
fn function_depth(state: &OwnershipState) -> usize {
    state.closure.as_ref().map_or(0, |frame| frame.depth())
}

fn record_drops_at_control_transfer(expr: &Expr, program: &Program, state: &OwnershipState, boundary: usize) {
    let drops = droppable_locals_up_to(state, boundary);
    if !drops.is_empty() {
        program.drops.borrow_mut().insert(expr, drops);
    }
}

/// A `break` or `continue`: drops the loop body's locals and records the
/// state in the loop's `list` of exits, for [`check_loop_body`].
fn leave_loop_body(
    expr: &Expr,
    program: &Program,
    state: &mut OwnershipState,
    list: impl FnOnce(&mut LoopExits) -> &mut Vec<OwnershipState>,
) {
    let boundary = state.loop_boundaries.last().copied().unwrap_or(0);
    record_drops_at_control_transfer(expr, program, state, boundary);
    if let Some(exits) = state.loop_exits.last() {
        let mut exit = state.clone();
        // The stored state must not hold its own loop's collector: an `Rc` cycle.
        exit.loop_exits.clear();
        list(&mut exits.borrow_mut()).push(exit);
    }
    state.reachable = false;
}

/// A `break` gives what `value` borrows to the `loop`, unless the owner is
/// dropped with this iteration.
fn check_break_value(value: &Expr, program: &Program, state: &OwnershipState, reporter: &mut Reporter) {
    let Some(exits) = state.loop_exits.last() else { return };
    let boundary = state.loop_boundaries.last().copied().unwrap_or(0);
    let ends_here = |origin: &BorrowOrigin| {
        let in_body = |id| state.scopes[boundary..].iter().any(|scope| scope.contains_key(&id));
        origin.local_escape
            || origin.owner.is_temporary()
            || origin_is_local(origin, state) && origin.owner.id.is_some_and(in_body)
    };
    let origins = borrow_origins_from_expr(value, program, state);
    if let Some(origin) = origins.iter().find(|origin| ends_here(origin)) {
        let drop_span = state.binding_scope_span(origin.owner.id).map(end_of_span);
        reporter.push(escaped_origin(origin, expr_span(value), drop_span));
        return;
    }
    exits.borrow_mut().values.extend(origins);
}

/// What the value of the `loop` with `body` borrows. The `break`s know, so a
/// loop not checked yet is checked on the side.
fn loop_origins(expr: &Expr, span: Span, body: &Block, program: &Program, state: &OwnershipState) -> Vec<BorrowOrigin> {
    if !program.expr_types.get(expr).is_some_and(|ty| program.type_may_hold(ty)) {
        return Vec::new();
    }
    let known = || program.loop_values.borrow().get(body).cloned();
    known().unwrap_or_else(|| {
        check_again(program, &mut Reporter::new(), |found| {
            check_loop_body(span, body, None, program, &mut state.clone(), found);
        });
        known().unwrap_or_default()
    })
}

/// Checks a loop body, then leaves `state` as it is after the loop: the merge
/// of every `break` and, for a `while` (one with a `condition`), of the loop's
/// entry, where its condition can first be false.
///
/// A borrow that one iteration leaves in an outer local is live when the next
/// one starts, so the body is checked again until no iteration leaves a new one.
fn check_loop_body(
    span: Span,
    body: &Block,
    condition: Option<&Expr>,
    program: &Program,
    state: &mut OwnershipState,
    reporter: &mut Reporter,
) {
    let before = state.clone();
    let mut entry = before.clone();
    let (mut body_state, mut exits) = check_iteration(body, &entry, program, reporter);
    while carry_borrows(&mut entry, std::iter::once(&body_state).chain(&exits.continues)) {
        (body_state, exits) = check_again(program, reporter, |again| {
            if let Some(condition) = condition {
                check_condition(condition, span, program, &mut entry.clone(), again);
            }
            check_iteration(body, &entry, program, again)
        });
    }
    let LoopExits { mut breaks, continues, values } = exits;
    program.loop_values.borrow_mut().insert(body, values);
    // Every path that starts another iteration: the end of the body and each `continue`.
    let repeats: Vec<_> = std::iter::once(&body_state).chain(&continues).filter(|repeat| repeat.reachable).collect();
    for scope_index in 0..before.scopes.len() {
        for (id, binding) in &before.scopes[scope_index] {
            let moved_at = repeats.iter().find_map(|repeat| {
                repeat
                    .scopes
                    .get(scope_index)
                    .and_then(|scope| scope.get(id))
                    .filter(|after| after.move_count > binding.move_count)
                    .and_then(|after| after.moved_at)
            });
            if let Some(moved_at) = moved_at {
                reporter.push(
                    Diagnostic::error(
                        "PACO-E0502",
                        span,
                        format!("loop body may move `{}` on more than one iteration", binding.name),
                    )
                    .with_secondary(moved_at, "value moved here"),
                );
            }
        }
    }
    if condition.is_some() {
        breaks.push(entry);
    }
    if !breaks.is_empty() {
        merge_many_branch_states(&before, &breaks, state);
    }
}

/// Runs `check` on code already checked once. What an earlier pass found is
/// kept, and not reported twice.
fn check_again<T>(program: &Program, reporter: &mut Reporter, check: impl FnOnce(&mut Reporter) -> T) -> T {
    let mut again = Reporter::new();
    reporter.diagnostics().iter().for_each(|known| again.push(known.clone()));
    let known = again.diagnostics().len();
    let tasks = program.tasks.borrow().clone();
    let checked = check(&mut again);
    program.tasks.replace(tasks);
    for found in &again.diagnostics()[known..] {
        let same = |known: &Diagnostic| known.code() == found.code() && known.primary().span == found.primary().span;
        if !reporter.diagnostics().iter().any(same) {
            reporter.push(found.clone());
        }
    }
    checked
}

/// Checks one iteration of a loop that starts in the state `entry`.
fn check_iteration(
    body: &Block,
    entry: &OwnershipState,
    program: &Program,
    reporter: &mut Reporter,
) -> (OwnershipState, LoopExits) {
    let mut state = entry.clone();
    let exits = Rc::new(RefCell::new(LoopExits::default()));
    state.loop_boundaries.push(state.scopes.len());
    state.loop_exits.push(exits.clone());
    check_block(body, program, &mut state, reporter);
    state.loop_boundaries.pop();
    state.loop_exits.pop();
    (state, exits.take())
}

/// Adds to `entry` the borrows its locals hold at the end of an iteration, and
/// returns whether there was a new one.
fn carry_borrows<'a>(entry: &mut OwnershipState, ends: impl Iterator<Item = &'a OwnershipState>) -> bool {
    let mut carried = false;
    // The next iteration has a new `&mut` in each of its own locals, and what
    // the old one was made from is held apart.
    let outer: HashSet<LocalId> = entry.scopes.iter().flat_map(|scope| scope.keys().copied()).collect();
    let is_from_iteration =
        |borrow: &BorrowBinding| borrow.owner.is_referent() && borrow.owner.id.is_some_and(|id| !outer.contains(&id));
    for end in ends.filter(|end| end.reachable) {
        for (before, after) in entry.scopes.iter_mut().zip(&end.scopes) {
            for (id, binding) in before {
                let held = after.get(id).into_iter().flat_map(|after| &after.borrows);
                for borrow in held.filter(|borrow| !is_from_iteration(borrow)) {
                    if !holds_borrow(&binding.borrows, borrow) {
                        binding.borrows.push(borrow.clone());
                        carried = true;
                    }
                }
            }
        }
    }
    carried
}

/// Whether `borrows` has `borrow`, taken at the same place in the source.
fn holds_borrow(borrows: &[BorrowBinding], borrow: &BorrowBinding) -> bool {
    borrows.iter().any(|known| {
        same_borrow(known, borrow) && known.created_at == borrow.created_at && known.field_path == borrow.field_path
    })
}

fn check_call(callee: &Expr, args: &[Expr], program: &Program, state: &mut OwnershipState, reporter: &mut Reporter) {
    let Expr::Ident(name, _) = callee else {
        check_value_call(callee, args, program, state, reporter);
        return;
    };
    if state.get(callee).is_some() {
        check_value_call(callee, args, program, state, reporter);
        return;
    }
    let is_builtin = |builtin: &str| name == builtin && !program.functions.contains_key(name);
    if is_builtin("spawn_blocking")
        && let [work] = args
    {
        let span = expr_span(work);
        check_value_crossing(work, span, program, state, reporter);
        check_result_crossing(work, span, program, reporter);
    }
    let temporaries = check_argument_temporary_borrow_conflicts(args, program, state, reporter);
    if is_builtin("print") || is_builtin("panic") || is_builtin("todo") || program.test_asserts.contains(name) {
        for arg in args {
            check_expr_with_temporary_borrows(arg, &temporaries, program, state, reporter);
        }
        return;
    }
    let signature = program.functions.get(name);
    for (index, arg) in args.iter().enumerate() {
        let param = signature.and_then(|signature| signature.params.get(index));
        if is_variant_constructor(name, program) {
            consume_expr_with_temporary_borrows(arg, &temporaries, program, state, reporter);
        } else {
            check_argument(arg, param, &temporaries, program, state, reporter);
        }
    }
    if let Some(signature) = signature {
        store_argument_borrows(args, &signature.params, program, state, reporter);
    }
}

fn collect_pattern_ids(pattern: &Pat, locals: &Locals, ids: &mut HashSet<LocalId>) {
    match pattern {
        Pat::Ident(..) => ids.extend(locals.pat(pattern)),
        Pat::Binding { pattern: inner, .. } => {
            ids.extend(locals.pat(pattern));
            collect_pattern_ids(inner, locals, ids);
        }
        Pat::Tuple(items, _) | Pat::Enum { fields: items, .. } | Pat::Or(items, _) => {
            items.iter().for_each(|item| collect_pattern_ids(item, locals, ids));
        }
        Pat::Struct { fields, .. } => fields.iter().for_each(|(_, item)| collect_pattern_ids(item, locals, ids)),
        Pat::Reference { pattern: inner, .. } => collect_pattern_ids(inner, locals, ids),
        Pat::Range { .. } | Pat::Wildcard(_) | Pat::Literal(..) | Pat::Splice(..) => {}
    }
}

/// Whether calling a method on `receiver` can copy it: a `dyn` reached through
/// an `Rc` counts, as its methods only borrow.
fn receiver_is_copy(receiver: &Expr, ty: Option<&Ty>, program: &Program, state: &OwnershipState) -> bool {
    match shared_value(receiver, program) {
        Some(paco_types::Type::Dyn(_)) => Some(true),
        Some(shared) => type_is_copy(shared, &state.copy_names),
        None => typed_copy(receiver, program, state),
    }
    .unwrap_or_else(|| ty.is_some_and(|ty| ty_is_copy(ty, &state.copy_names)))
}

/// Whether the call is the native `len` of a slice, which only reads it.
fn is_slice_len(receiver: &Expr, method: &str, args: &[Expr], receiver_ty: Option<&Ty>, program: &Program) -> bool {
    let receiver_ty = receiver_ty.map(|ty| match ty {
        Ty::Borrow { ty, .. } => ty.as_ref(),
        other => other,
    });
    method == "len"
        && args.is_empty()
        && (matches!(receiver_ty, Some(Ty::Slice(..)))
            || matches!(used_type(receiver, program), Some(paco_types::Type::Slice(_))))
}

fn check_method_call(
    receiver: &Expr,
    method: &str,
    args: &[Expr],
    program: &Program,
    state: &mut OwnershipState,
    reporter: &mut Reporter,
) {
    let receiver_ty = used_ty(receiver, program, state);
    let shared = shared_value(receiver, program);
    scopes::note_spawn(receiver, args, program, state);
    if method == "send"
        && receiver_ty.as_ref().and_then(type_name).as_deref() == Some("Sender")
        && let Some(value) = args.first()
    {
        check_sent_value(value, program, state, reporter);
    }
    let signature = method_signature(receiver, method, program, state);
    let receiver_is_copy = receiver_is_copy(receiver, receiver_ty.as_ref(), program, state);
    let clones_fn = method == "clone" && callee_type(receiver, program).is_some();
    let receiver_is_borrowed = is_slice_len(receiver, method, args, receiver_ty.as_ref(), program)
        || signature.is_none() && is_native_method(receiver, method, program)
        || clones_fn
        || program.object_trait(receiver, method).is_some()
        || signature.and_then(|signature| signature.params.first()).is_some_and(|ty| matches!(ty, Ty::Borrow { .. }));
    let receiver_borrows = signature
        .and_then(|signature| signature.params.first())
        .and_then(|ty| match ty {
            Ty::Borrow { mutable, .. } => Some(*mutable),
            _ => None,
        })
        .map(|mutable| {
            conflicting_owners(receiver, mutable, state)
                .into_iter()
                .map(|(owner, mutable)| BorrowBinding {
                    owner,
                    mutable,
                    created_at: expr_span(receiver),
                    last_use: forever_span(),
                    local_escape: false,
                    field_path: None,
                })
                .collect::<Vec<_>>()
        })
        .unwrap_or_default();
    let reborrows_through_binding = root_place_name(receiver)
        .and_then(|root| state.get(root))
        .is_some_and(|binding| !binding.borrows.is_empty() && !holds_by_value(binding) && !lends_exclusively(binding));
    for receiver_borrow in receiver_borrows.iter().filter(|_| !reborrows_through_binding) {
        check_borrow_conflict(expr_span(receiver), receiver_borrow, state, reporter);
    }
    if let Some(borrow) = receiver_borrows.first() {
        check_reborrow_conflict(receiver, borrow.mutable, expr_span(receiver), state, reporter);
    }
    let stored_origins = stored_in_receiver(receiver, receiver_ty.as_ref(), signature, args, program, state);
    // The `&mut` borrow of a receiver starts at the call, once the arguments
    // have run: it conflicts with a borrow one of them passes in, not with
    // what computing them borrows.
    let borrow_starts_at_call =
        matches!(signature.and_then(|signature| signature.params.first()), Some(Ty::Borrow { mutable: true, .. }));
    let receiver_borrow_count = receiver_borrows.len();
    let mut temporaries =
        check_argument_temporary_borrow_conflicts_with(args, receiver_borrows, program, state, reporter);
    if borrow_starts_at_call {
        temporaries.drain(..receiver_borrow_count);
    }
    if place_root(receiver).is_none() {
        // A receiver that is a borrow some call returned is live already.
        temporaries.extend(temporary_borrows_for_expr(receiver, program, state));
    }
    let receiver_root =
        place_root(receiver).filter(|root| state.get(root).is_some_and(|binding| binding.moved_at.is_none()));
    let reborrowed = place_root(receiver).is_some() && is_unique_borrow(receiver, program, state);
    if receiver_is_copy || receiver_is_borrowed || reborrowed {
        check_expr_with_temporary_borrows(receiver, &temporaries, program, state, reporter);
    } else if shared.is_some() {
        check_expr_with_temporary_borrows(receiver, &temporaries, program, state, reporter);
        report_move_out_of_shared(receiver, reporter);
    } else {
        consume_expr_with_temporary_borrows(receiver, &temporaries, program, state, reporter);
    }
    let owned_receiver = !receiver_is_borrowed && shared.is_none() && !program.takes_borrow_as_self(receiver, method);
    if owned_receiver && signature.is_some() {
        check_receiver_is_owned(receiver, method, program, state, reporter);
    }
    check_method_arguments(args, signature, &temporaries, program, state, reporter);
    if borrow_starts_at_call && let Some(root) = receiver_root {
        check_ident_use(root, state, reporter);
    }
    // The receiver holds the arguments once the call has read them.
    store_borrows(receiver, &stored_origins, true, expr_span(receiver), program, state, reporter);
}

/// What a call of a method that takes `&mut self` may leave in the receiver.
fn stored_in_receiver(
    receiver: &Expr,
    receiver_ty: Option<&Ty>,
    signature: Option<&FunctionSignature>,
    args: &[Expr],
    program: &Program,
    state: &OwnershipState,
) -> Vec<BorrowOrigin> {
    let Some((Ty::Borrow { mutable: true, .. }, params)) =
        signature.and_then(|signature| signature.params.split_first())
    else {
        return Vec::new();
    };
    // A borrow parameter is a lookup key, and a function one a callback, unless
    // the receiver's own fields are declared to hold borrows.
    let holds_borrows = receiver_ty
        .and_then(type_name)
        .is_some_and(|name| ty_may_hold_borrow(&Ty::Path(vec![name], expr_span(receiver)), program));
    let holder = argument_ty(receiver, program, state).map(without_borrow);
    let has_room_for = |arg: &Expr| {
        holder.as_ref().is_none_or(|holder| program.has_room_for(holder, argument_ty(arg, program, state).as_ref()))
    };
    params
        .iter()
        .zip(args)
        .filter(|(param, _)| match param {
            Ty::Borrow { .. } | Ty::Fn { .. } => holds_borrows,
            _ => ty_may_hold_borrow_or_generic(param, program),
        })
        .filter(|(_, arg)| has_room_for(arg))
        .flat_map(|(_, arg)| kept_origins(arg, program, state))
        .collect()
}

/// Whether the call is a method the compiler supplies on a `string` or a
/// tuple, which only reads its receiver.
fn is_native_method(receiver: &Expr, method: &str, program: &Program) -> bool {
    matches!(method, "hash" | "eq" | "cmp" | "clone" | "display")
        && matches!(program.expr_types.get(receiver), Some(paco_types::Type::String | paco_types::Type::Tuple(_)))
}

/// A method call's arguments, after its receiver: each one a `Copy`
/// parameter takes is read, and every other one moves.
fn check_method_arguments(
    args: &[Expr],
    signature: Option<&FunctionSignature>,
    temporaries: &[BorrowBinding],
    program: &Program,
    state: &mut OwnershipState,
    reporter: &mut Reporter,
) {
    for (index, arg) in args.iter().enumerate() {
        let param = signature.and_then(|signature| signature.params.get(index + 1));
        check_argument(arg, param, temporaries, program, state, reporter);
    }
}

fn check_argument_temporary_borrow_conflicts(
    args: &[Expr],
    program: &Program,
    state: &OwnershipState,
    reporter: &mut Reporter,
) -> Vec<BorrowBinding> {
    check_argument_temporary_borrow_conflicts_with(args, Vec::new(), program, state, reporter)
}

fn check_argument_temporary_borrow_conflicts_with(
    args: &[Expr],
    initial: Vec<BorrowBinding>,
    program: &Program,
    state: &OwnershipState,
    reporter: &mut Reporter,
) -> Vec<BorrowBinding> {
    let mut temporaries = initial;
    // What a `&mut` argument lends conflicts with another argument that keeps a
    // borrow of it, not with one that only reads it to compute a value.
    let mut lent = Vec::new();
    for arg in args {
        let referents = lent_referents(arg, true, program, state).into_iter().map(BorrowBinding::from);
        let kept = temporary_borrows_for_expr(arg, program, state);
        // The branches of one argument may lend the same place: only one runs.
        let (kept_before, lent_before) = (temporaries.len(), lent.len());
        for (borrow, is_kept) in
            kept.into_iter().map(|borrow| (borrow, true)).chain(referents.map(|lent| (lent, false)))
        {
            // The borrows that one variable holds were checked when it took them.
            let others = if is_kept && place_root(arg).is_none() { temporaries.len() } else { kept_before };
            if let Some(existing) = temporaries[..others]
                .iter()
                .chain(&lent[..lent_before])
                .find(|existing| existing.owner.overlaps(&borrow.owner) && (existing.mutable || borrow.mutable))
            {
                reporter.push(with_borrow_labels(
                    Diagnostic::error(
                        "PACO-E0605",
                        expr_span(arg),
                        format!(
                            "cannot borrow `{}` because another call argument already borrows it",
                            borrow.owner.place()
                        ),
                    ),
                    existing,
                    state,
                ));
                return temporaries;
            }
            if is_kept { temporaries.push(borrow) } else { lent.push(borrow) }
        }
    }
    temporaries
}

fn check_expr_with_temporary_borrows(
    expr: &Expr,
    borrows: &[BorrowBinding],
    program: &Program,
    state: &mut OwnershipState,
    reporter: &mut Reporter,
) {
    let current = temporary_borrows_for_expr(expr, program, state);
    let original_len = push_temporary_borrows_except(state, borrows, &current);
    check_expr(expr, program, state, reporter);
    state.temporary_borrows.truncate(original_len);
}

fn consume_expr_with_temporary_borrows(
    expr: &Expr,
    borrows: &[BorrowBinding],
    program: &Program,
    state: &mut OwnershipState,
    reporter: &mut Reporter,
) {
    let current = if borrows.is_empty() { Vec::new() } else { temporary_borrows_for_expr(expr, program, state) };
    let original_len = push_temporary_borrows_except(state, borrows, &current);
    consume_expr(expr, program, state, reporter);
    state.temporary_borrows.truncate(original_len);
}

fn push_temporary_borrows_except(
    state: &mut OwnershipState,
    borrows: &[BorrowBinding],
    excluded: &[BorrowBinding],
) -> usize {
    let original_len = state.temporary_borrows.len();
    state.temporary_borrows.extend(
        borrows.iter().filter(|borrow| !excluded.iter().any(|excluded| same_borrow(borrow, excluded))).cloned().map(
            |mut borrow| {
                borrow.last_use = forever_span();
                borrow
            },
        ),
    );
    original_len
}

fn temporary_borrows_for_expr(expr: &Expr, program: &Program, state: &OwnershipState) -> Vec<BorrowBinding> {
    borrow_origins_from_expr(expr, program, state).into_iter().map(BorrowBinding::from).collect()
}

fn same_borrow(left: &BorrowBinding, right: &BorrowBinding) -> bool {
    left.owner == right.owner && left.mutable == right.mutable
}

/// A shared borrow of the place `expr`, for an operand that is
/// read in place only after its later siblings have run.
fn held_place(expr: &Expr, state: &OwnershipState) -> Option<BorrowBinding> {
    place_root(expr).filter(|root| state.get(root).is_some())?;
    Some(BorrowBinding {
        owner: state.place(expr)?,
        mutable: false,
        created_at: expr_span(expr),
        last_use: forever_span(),
        local_escape: false,
        field_path: None,
    })
}

fn expr_span(expr: &Expr) -> Span {
    match expr {
        Expr::Literal(_, span)
        | Expr::Ident(_, span)
        | Expr::Return(_, span)
        | Expr::Break(_, span)
        | Expr::Continue(span)
        | Expr::Quote(_, span)
        | Expr::Splice(_, span)
        | Expr::Yield(_, span)
        | Expr::Tuple(_, span)
        | Expr::Array(_, span)
        | Expr::ArrayRepeat { span, .. } => *span,
        Expr::Block(block) => block.span,
        Expr::Unsafe(_, span) => *span,
        Expr::If { span, .. }
        | Expr::Loop { span, .. }
        | Expr::While { span, .. }
        | Expr::Match { span, .. }
        | Expr::Call { span, .. }
        | Expr::MethodCall { span, .. }
        | Expr::AssociatedCall { span, .. }
        | Expr::Binary { span, .. }
        | Expr::Unary { span, .. }
        | Expr::Assign { span, .. }
        | Expr::Field { span, .. }
        | Expr::Index { span, .. }
        | Expr::Spawn { span, .. }
        | Expr::Closure { span, .. }
        | Expr::Select { span, .. }
        | Expr::Comptime { span, .. }
        | Expr::StructLiteral { span, .. }
        | Expr::Borrow { span, .. }
        | Expr::Try { span, .. }
        | Expr::Cast { span, .. } => *span,
    }
}

/// A borrow that stays live for the rest of the expression that created it,
/// such as the `&self` of a method call.
fn forever_span() -> Span {
    Span::new_root(usize::MAX, usize::MAX)
}

/// A zero-width span at the closing brace of `span`, where a local is dropped.
fn end_of_span(span: Span) -> Span {
    let end = span.end();
    span.with_range(end.saturating_sub(1), end)
}

/// The zero-width span right after `span`.
fn after_span(span: Span) -> Span {
    span.with_range(span.end(), span.end())
}

fn check_match(
    scrutinee: &Expr,
    arms: &[MatchArm],
    program: &Program,
    state: &mut OwnershipState,
    reporter: &mut Reporter,
) {
    check_match_with(scrutinee, arms, check_expr, program, state, reporter);
}

/// Checks a `match`, each arm's body with `check_body`: `check_expr` when the
/// value is read, `consume_expr` when it moves.
fn check_match_with(
    scrutinee: &Expr,
    arms: &[MatchArm],
    check_body: fn(&Expr, &Program, &mut OwnershipState, &mut Reporter),
    program: &Program,
    state: &mut OwnershipState,
    reporter: &mut Reporter,
) {
    let borrowed = program.borrowed_matches.get(scrutinee).copied();
    let scrutinee_origins = match_origins(scrutinee, program, state);
    let (subject_ty, scrutinee_copy) = match_subject(scrutinee, program, state);
    if scrutinee_copy || borrowed.is_some() || matches_referent(scrutinee, program) {
        check_expr(scrutinee, program, state, reporter);
    } else {
        consume_expr(scrutinee, program, state, reporter);
    }
    if let Some(mutable) = borrowed
        && arms.iter().any(|arm| pattern_names_value(&arm.pattern, program))
    {
        let span = expr_span(scrutinee);
        for borrow in temporary_borrow_bindings(mutable, scrutinee, span, state) {
            check_borrow_conflict(span, &borrow, state, reporter);
        }
    }
    let before = state.clone();
    let mut branch_states = Vec::new();
    for arm in arms {
        let mut arm_state = before.clone();
        arm_state.push_scope(expr_span(&arm.body));
        let mut uses = HashMap::new();
        if let Some(guard) = &arm.guard {
            collect_expr_uses(guard, &program.locals, &mut uses);
        }
        collect_expr_uses(&arm.body, &program.locals, &mut uses);
        arm_state.last_uses.push(uses);
        bind_pattern(&arm.pattern, scrutinee_copy, subject_ty.clone(), program, &mut arm_state);
        bind_pattern_origins(&arm.pattern, &scrutinee_origins, program, &mut arm_state);
        let taken = Some(scrutinee).filter(|_| borrowed.is_none() && !matches_referent(scrutinee, program));
        keep_until_drop(&arm.pattern, taken, after_span(expr_span(&arm.body)), program, &mut arm_state);
        if let Some(guard) = &arm.guard {
            check_expr(guard, program, &mut arm_state, reporter);
            report_bindings_moved_by_guard(&arm.pattern, program, &mut arm_state, reporter);
        }
        check_body(&arm.body, program, &mut arm_state, reporter);
        if arm_state.reachable {
            check_scope_end_escapes(expr_span(&arm.body), &arm_state, reporter);
        }
        arm_state.last_uses.pop();
        arm_state.pop_scope();
        branch_states.push(arm_state);
    }
    if !branch_states.is_empty() {
        merge_many_branch_states(&before, &branch_states, state);
    }
}

/// A guard may reject its arm, so it can't give away what the pattern bound.
fn report_bindings_moved_by_guard(
    pattern: &Pat,
    program: &Program,
    state: &mut OwnershipState,
    reporter: &mut Reporter,
) {
    let mut ids = HashSet::new();
    collect_pattern_ids(pattern, &program.locals, &mut ids);
    let mut ids: Vec<_> = ids.into_iter().collect();
    ids.sort();
    for id in ids {
        let Some(binding) = state.binding_by_id_mut(Some(id)) else { continue };
        let Some(moved_at) = binding.moved_at.take() else { continue };
        let name = &binding.name;
        reporter.push(
            Diagnostic::error(
                "PACO-E0504",
                moved_at,
                format!("cannot move out of `{name}`: it is bound by an arm this guard may reject; borrow it or `clone()` it"),
            )
            .with_note(format!("`&{name}` borrows it and `{name}.clone()` copies it"))
            .with_fix(Applicability::Review, "clone it", vec![after(moved_at, ".clone()")]),
        );
    }
}

/// What the names a `match` on `scrutinee` binds may borrow.
fn match_origins(scrutinee: &Expr, program: &Program, state: &OwnershipState) -> Vec<BorrowOrigin> {
    let Some(&mutable) = program.borrowed_matches.get(scrutinee) else {
        return borrow_origins_from_expr(scrutinee, program, state);
    };
    places::place_borrow_origins(scrutinee, mutable, expr_span(scrutinee), program, state)
}

fn pattern_names_value(pattern: &Pat, program: &Program) -> bool {
    let mut ids = HashSet::new();
    collect_pattern_ids(pattern, &program.locals, &mut ids);
    !ids.is_empty()
}

/// Borrow-checks a `quote { .. }` template's splice points only
/// (`phase-9-comptime` Decision 7) — mirrors `paco-resolve`'s/
/// `paco-types`' own quote handling: the template's own literal
/// structure is not real code yet, only each splice's own inner
/// expression is.
fn check_quote_splices(body: &QuoteBody, program: &Program, state: &mut OwnershipState, reporter: &mut Reporter) {
    struct SpliceChecker<'p, 's, 'r> {
        program: &'p Program,
        state: &'s mut OwnershipState,
        reporter: &'r mut Reporter,
    }
    impl Visit for SpliceChecker<'_, '_, '_> {
        fn visit_expr(&mut self, expr: &Expr) {
            if let Expr::Splice(inner, _) = expr {
                check_expr(inner, self.program, self.state, self.reporter);
                return;
            }
            walk_expr(self, expr);
        }

        fn visit_item(&mut self, item: &Item) {
            if let Item::Methods(block) = item
                && let Ty::Splice(inner, _) = &block.target
            {
                check_expr(inner, self.program, self.state, self.reporter);
            }
            ast::walk_item(self, item);
        }
    }
    let mut checker = SpliceChecker { program, state, reporter };
    paco_syntax::ast::walk_quote_body(&mut checker, body);
    paco_syntax::ast::visit_template_ty_splices(body, &mut |splice| check_expr(splice, program, state, reporter));
}

/// Whether reading `expr` copies it, or its type was already reported.
fn expr_is_copy_or_unknown(expr: &Expr, program: &Program, state: &OwnershipState) -> bool {
    match program.expr_types.get(expr) {
        Some(paco_types::Type::Error | paco_types::Type::Unknown | paco_types::Type::Never) => true,
        _ => expr_is_copy(expr, program, state),
    }
}

/// Whether `expr` is the `self` of a method that borrows it, read as a value
/// that does not copy. The type checker gives such a `self` its referent's
/// type, or the borrow where one is expected.
fn moves_borrowed_self(expr: &Expr, program: &Program, state: &OwnershipState) -> bool {
    matches!(expr, Expr::Ident(name, _) if name == "self")
        && state.get(expr).is_some_and(|binding| matches!(binding.ty, Some(Ty::Borrow { .. })))
        && program.expr_types.get(expr).is_some_and(|ty| {
            !matches!(
                ty,
                paco_types::Type::Borrow { .. }
                    | paco_types::Type::Error
                    | paco_types::Type::Unknown
                    | paco_types::Type::Never
            ) && !paco_types::is_copy(ty, &state.copy_names)
        })
}

/// Why the place `expr` can't be moved out of.
fn unowned_reason(expr: &Expr, program: &Program, state: &OwnershipState) -> &'static str {
    match expr {
        _ if program.opens_owned_box(expr) => "inside a `Box`",
        Expr::Field { base, .. } if shared_value(base, program).is_some() => "inside an `Rc` or `Arc`",
        Expr::Index { .. } => "an element of a collection",
        Expr::Unary { op: UnaryOp::Deref, expr, .. } if program.is_box(expr) => unowned_reason(expr, program, state),
        Expr::Unary { op: UnaryOp::Deref, .. } => "behind a borrow",
        Expr::Field { base, .. } if program.opens_owned_box(base) => "inside a `Box`",
        Expr::Field { base, .. }
            if !expr_ty(base, program, state).is_some_and(|ty| matches!(ty, Ty::Borrow { .. })) =>
        {
            unowned_reason(base, program, state)
        }
        _ => "behind a borrow",
    }
}

fn report_move_out_of_drop_type(base: &Expr, span: Span, reporter: &mut Reporter) {
    reporter.push(Diagnostic::error(
        "PACO-E0503",
        span,
        format!(
            "cannot move a field out of `{}`: its type has a `drop` method (moving out of a borrow, an index or a capture is `PACO-E0504`)",
            paco_syntax::fmt::format_expr(base)
        ),
    ));
}

/// A method that takes `self` by value, called on the value an `Rc` holds.
fn report_move_out_of_shared(receiver: &Expr, reporter: &mut Reporter) {
    let place = paco_syntax::fmt::format_expr(receiver);
    let message =
        format!("cannot move the value out of `{place}`: other owners may share it; borrow it or `clone()` it");
    reporter.push(
        Diagnostic::error("PACO-E0504", expr_span(receiver), message)
            .with_note(format!("`{place}.get()` borrows it and `{place}.get().clone()` copies it"))
            .with_fix(Applicability::Review, "clone it", vec![after(expr_span(receiver), ".get().clone()")]),
    );
}

/// A method that takes `self` moves the receiver, so a borrow of a value that is
/// not `Copy` can't be one. Consuming the receiver reports a place behind a
/// shared borrow; a borrow itself, and a place behind a `&mut`, are left to here.
fn check_receiver_is_owned(
    receiver: &Expr,
    method: &str,
    program: &Program,
    state: &OwnershipState,
    reporter: &mut Reporter,
) {
    if lends_owned_value(receiver, program, state) {
        report_method_moves_out_of_borrow(receiver, method, reporter);
    } else if place_root(receiver).is_some()
        && is_unique_borrow(receiver, program, state)
        && !expr_is_copy(receiver, program, state)
    {
        report_move_out_of_place(receiver, "behind a borrow", reporter);
    }
}

/// Whether `receiver` is a borrow of a value that is not `Copy`, which a method
/// that takes `self` would move out of its owner.
fn lends_owned_value(receiver: &Expr, program: &Program, state: &OwnershipState) -> bool {
    let Some(mut ty) = program.expr_types.get(receiver) else { return false };
    if !matches!(ty, paco_types::Type::Borrow { .. }) {
        return false;
    }
    while let paco_types::Type::Borrow { ty: inner, .. } = ty {
        ty = inner;
    }
    type_is_copy(ty, &state.copy_names) == Some(false)
}

fn report_method_moves_out_of_borrow(receiver: &Expr, method: &str, reporter: &mut Reporter) {
    let (owner, moved) = match receiver {
        Expr::Borrow { expr, .. } => (expr.as_ref(), ""),
        _ => (receiver, "*"),
    };
    let place = paco_syntax::fmt::format_expr(owner);
    let message = format!("cannot move out of `{moved}{place}`: it is behind a borrow; borrow it or `clone()` it");
    reporter.push(
        Diagnostic::error("PACO-E0504", expr_span(receiver), message)
            .with_note(format!("`{method}` takes `self` by value; `{place}.clone()` copies it"))
            .with_fix(
                Applicability::Review,
                format!("use `{place}.clone()`"),
                vec![Edit::new(expr_span(receiver), format!("{place}.clone()"))],
            ),
    );
}

/// `text` written right after `span`.
fn after(span: Span, text: &str) -> Edit {
    Edit::new(span.with_range(span.end(), span.end()), text)
}

fn report_move_out_of_place(expr: &Expr, reason: &str, reporter: &mut Reporter) {
    let place = paco_syntax::fmt::format_expr(expr);
    let (borrow, clone) = match expr {
        Expr::Unary { op: UnaryOp::Deref, expr, .. } => {
            let pointer = paco_syntax::fmt::format_expr(expr);
            (pointer.clone(), format!("{pointer}.clone()"))
        }
        _ => (format!("&{place}"), format!("{place}.clone()")),
    };
    reporter.push(
        Diagnostic::error(
            "PACO-E0504",
            expr_span(expr),
            format!("cannot move out of `{place}`: it is {reason}; borrow it or `clone()` it"),
        )
        .with_note(format!("`{borrow}` borrows it and `{clone}` copies it"))
        .with_fix(Applicability::Review, format!("use `{clone}`"), vec![Edit::new(expr_span(expr), clone)]),
    );
}

/// Whether `*expr`, with `expr` a `Box`, is a place this function owns, so
/// that its value can move out: a local, or a part of one reached through
/// fields and `*` only.
fn owns_boxed_place(expr: &Expr, program: &Program, state: &OwnershipState) -> bool {
    let borrowed = |ty: Option<Ty>| matches!(ty, Some(Ty::Borrow { .. } | Ty::RawPointer { .. }));
    match expr {
        _ if program.opens_owned_box(expr) => false,
        Expr::Ident(..) => !borrowed(state.get(expr).and_then(|binding| binding.ty.clone())),
        Expr::Field { base, .. } => !borrowed(expr_ty(base, program, state)) && owns_boxed_place(base, program, state),
        Expr::Unary { op: UnaryOp::Deref, expr, .. } => program.is_box(expr) && owns_boxed_place(expr, program, state),
        Expr::Index { .. } => false,
        _ => true,
    }
}

/// The first part of the place `expr` whose type has a `drop` of its own.
fn part_with_drop<'e>(expr: &'e Expr, program: &Program, state: &OwnershipState) -> Option<&'e Expr> {
    let inner = match expr {
        Expr::Field { base, .. } => part_with_drop(base, program, state),
        Expr::Unary { op: UnaryOp::Deref, expr, .. } => part_with_drop(expr, program, state),
        _ => None,
    };
    inner.or_else(|| expr_ty(expr, program, state).is_some_and(|ty| ty_has_drop(&ty, program)).then_some(expr))
}

fn consume_expr(expr: &Expr, program: &Program, state: &mut OwnershipState, reporter: &mut Reporter) {
    match expr {
        _ if program.opens_owned_box(expr) => {
            check_expr(expr, program, state, reporter);
            if !expr_is_copy_or_unknown(expr, program, state) {
                report_move_out_of_place(expr, "inside a `Box`", reporter);
            }
        }
        Expr::Ident(_, span) => {
            if moves_borrowed_self(expr, program, state) {
                check_expr(expr, program, state, reporter);
                report_move_out_of_place(expr, "behind a borrow", reporter);
            } else if state.get(expr).is_some_and(|binding| binding.copy) || reads_copy(expr, program, state) {
                check_expr(expr, program, state, reporter);
            } else if let Some(id) = state.id(expr) {
                consume_local(id, *span, state, reporter);
            }
        }
        Expr::Field { base, span, .. } => {
            if expr_is_copy_or_unknown(expr, program, state) {
                check_expr(base, program, state, reporter);
                return;
            }
            let root = place_root(base);
            let root_ty = root.and_then(|root| expr_ty(root, program, state));
            let owned_root = matches!(root, Some(Expr::Ident(..)))
                && !program.opens_owned_box(base)
                && !root_ty.as_ref().is_some_and(|ty| matches!(ty, Ty::Borrow { .. } | Ty::RawPointer { .. }));
            let owned_root = owned_root && !is_shared_place(expr, program);
            let has_index = place_has_index(base);
            // Moving a non-`Copy` field out of an owned local is an ordinary
            // partial move: this checker has no per-field state, so it
            // conservatively treats it as moving the whole root binding —
            // sound, since nothing later can use a remaining field without
            // the flat, whole-binding move tracking flagging it.
            if owned_root && !has_index {
                if let Some(part) = part_with_drop(base, program, state) {
                    check_expr(base, program, state, reporter);
                    report_move_out_of_drop_type(part, *span, reporter);
                } else {
                    consume_expr(base, program, state, reporter);
                }
                return;
            }
            check_expr(base, program, state, reporter);
            if root.is_none() {
                if is_shared_place(expr, program) {
                    report_move_out_of_place(expr, unowned_reason(expr, program, state), reporter);
                    return;
                }
                // The rest of a temporary is dropped, unless it has a `drop`.
                let base_ty = expr_ty(base, program, state);
                if base_ty.is_some_and(|ty| !matches!(ty, Ty::Borrow { .. }) && ty_has_drop(&ty, program)) {
                    report_move_out_of_drop_type(base, *span, reporter);
                }
                return;
            }
            report_move_out_of_place(expr, unowned_reason(expr, program, state), reporter);
        }
        Expr::Unary { op: UnaryOp::Deref, expr: pointer, .. }
            if program.is_box(pointer)
                && !expr_is_copy_or_unknown(expr, program, state)
                && owns_boxed_place(pointer, program, state) =>
        {
            consume_expr(pointer, program, state, reporter)
        }
        Expr::Index { .. } | Expr::Unary { op: UnaryOp::Deref, .. } => {
            check_expr(expr, program, state, reporter);
            if !expr_is_copy_or_unknown(expr, program, state) {
                report_move_out_of_place(expr, unowned_reason(expr, program, state), reporter);
            }
        }
        Expr::Block(block) | Expr::Unsafe(block, _) => consume_block(block, program, state, reporter),
        Expr::If { condition, then_branch, else_branch, .. } => {
            check_expr(condition, program, state, reporter);
            let before = state.clone();
            let mut then_state = before.clone();
            consume_block(then_branch, program, &mut then_state, reporter);
            let mut else_state = before.clone();
            if let Some(else_branch) = else_branch {
                consume_expr(else_branch, program, &mut else_state, reporter);
            }
            merge_branch_states(&before, &then_state, &else_state, state);
        }
        Expr::Match { scrutinee, arms, .. } => consume_match(scrutinee, arms, program, state, reporter),
        Expr::Select { arms, default, .. } => {
            check_select(arms, default.as_ref(), consume_expr, program, state, reporter)
        }
        _ => check_expr(expr, program, state, reporter),
    }
}

fn check_let(
    statement: &LetStmt,
    last_uses: &HashMap<LocalId, Span>,
    program: &Program,
    state: &mut OwnershipState,
    reporter: &mut Reporter,
) {
    let value = statement.value.as_ref().map(|value| for_iter_value(value, program, state));
    let binding_ty = statement.ty.clone().or_else(|| value.and_then(|expr| value_ty(expr, program, state)));
    let typed = statement.ty.is_none().then(|| value.and_then(|value| typed_copy(value, program, state))).flatten();
    let copy = typed.unwrap_or_else(|| {
        binding_ty.as_ref().map_or_else(
            || value.is_some_and(|expr| expr_is_copy(expr, program, state)),
            |ty| ty_is_copy(ty, &state.copy_names),
        )
    });
    if let Some(value) = value {
        if copy {
            check_expr(value, program, state, reporter);
        } else {
            consume_expr(value, program, state, reporter);
        }
    }
    let mut borrows = borrow_bindings(value, &statement.pattern, last_uses, program, state);
    keep_loop_temporaries(&statement.pattern, &mut borrows, state);
    if let Some(Expr::Block(block)) = value
        && let Some(escaped) = borrows.iter().find(|borrow| borrow.local_escape)
    {
        reporter.push(escaped_borrow(&escaped.owner.name, block.span, Some(end_of_span(block.span))));
        borrows.retain(|borrow| !borrow.local_escape);
    }
    define_let_pattern(
        &statement.pattern,
        matches!(value, Some(Expr::Borrow { .. } | Expr::Closure { .. })),
        copy,
        binding_ty,
        borrows,
        program,
        state,
        reporter,
    );
}

/// The temporaries that `e` makes in `for x in e` live until the loop ends, so
/// they have an owner in the loop's own scope.
fn keep_loop_temporaries(pattern: &Pat, borrows: &mut [BorrowBinding], state: &mut OwnershipState) {
    if !matches!(pattern, Pat::Ident(name, _) if name.starts_with(ast::FOR_CURSOR_PREFIX)) {
        return;
    }
    let Some(LocalId(cursor)) = state.locals.pat(pattern) else { return };
    // No local that the program names has an id this high.
    let owner = Owner::local(Some(LocalId(u32::MAX / 2 + cursor)), TEMPORARY_BORROW_OWNER.to_string());
    let mut kept = false;
    for borrow in borrows.iter_mut().filter(|borrow| borrow.owner.is_temporary()) {
        borrow.owner = owner.clone();
        kept = true;
    }
    if kept {
        state.define_owner(owner);
    }
}

/// A desugared `for`'s `e.$iter()` (`ast::FOR_ITER_METHOD`) is `e` itself
/// when `e` is already an iterator, so it moves `e` like `let it = e`;
/// otherwise it stays the call `method_signature` reads as `e.iter()`.
fn for_iter_value<'e>(value: &'e Expr, program: &Program, state: &OwnershipState) -> &'e Expr {
    match value {
        Expr::MethodCall { receiver, method, .. }
            if method == ast::FOR_ITER_METHOD
                && (method_signature(receiver, "next", program, state).is_some()
                    || method_signature(receiver, method, program, state).is_none()) =>
        {
            receiver
        }
        _ => value,
    }
}

fn consume_block(block: &Block, program: &Program, state: &mut OwnershipState, reporter: &mut Reporter) {
    check_block_with(block, consume_expr, program, state, reporter);
}

fn consume_match(
    scrutinee: &Expr,
    arms: &[MatchArm],
    program: &Program,
    state: &mut OwnershipState,
    reporter: &mut Reporter,
) {
    check_match_with(scrutinee, arms, consume_expr, program, state, reporter);
}

fn check_discarded_expr(expr: &Expr, program: &Program, state: &mut OwnershipState, reporter: &mut Reporter) {
    if expr_is_copy(expr, program, state) {
        check_expr(expr, program, state, reporter);
    } else {
        consume_expr(expr, program, state, reporter);
    }
}

/// Checks a call's argument. A `&mut T` place is reborrowed for the call, so
/// its binding stays usable afterwards; a value that copies is read, and any
/// other one moves.
fn check_argument(
    arg: &Expr,
    param: Option<&Ty>,
    temporaries: &[BorrowBinding],
    program: &Program,
    state: &mut OwnershipState,
    reporter: &mut Reporter,
) {
    let read = typed_copy(arg, program, state) == Some(true)
        || param.is_some_and(|ty| matches!(ty, Ty::Borrow { .. }) || ty_is_copy(ty, &state.copy_names))
        || (place_root(arg).is_some() && is_unique_borrow(arg, program, state));
    if read {
        check_expr_with_temporary_borrows(arg, temporaries, program, state, reporter);
    } else {
        consume_expr_with_temporary_borrows(arg, temporaries, program, state, reporter);
    }
}

fn is_unique_borrow(expr: &Expr, program: &Program, state: &OwnershipState) -> bool {
    // The recorded type of a receiver may already be the referent's, as for
    // `self.len()` with `self: &mut []T`; its declared type says it is a borrow.
    matches!(program.expr_types.get(expr), Some(paco_types::Type::Borrow { mutable: true, .. }))
        || matches!(expr_ty(expr, program, state), Some(Ty::Borrow { mutable: true, .. }))
}

fn check_ident_use(expr: &Expr, state: &OwnershipState, reporter: &mut Reporter) {
    if let Some(binding) = state.get(expr) {
        check_local_use(binding, expr_span(expr), reporter);
    }
}

/// Reports a read of the place `expr` that something else can change through a
/// live `&mut`. A use that borrows the place reports that conflict itself.
fn check_read_while_mutably_borrowed(expr: &Expr, state: &OwnershipState, reporter: &mut Reporter) {
    let span = expr_span(expr);
    let reported = reporter.diagnostics().iter().any(|diagnostic| {
        let primary = diagnostic.primary().span;
        matches!(diagnostic.code(), "PACO-E0604" | "PACO-E0605" | "PACO-E0607")
            && primary.anchor() == span.anchor()
            && primary.start() <= span.start()
            && span.end() <= primary.end()
    });
    let Some(read) = held_place(expr, state).filter(|_| !reported) else { return };
    let changed = state
        .scopes
        .iter()
        .flat_map(|scope| scope.values())
        .filter(|holder| !holder.is_released(state.current_statement))
        .flat_map(|holder| &holder.borrows)
        .any(|borrow| {
            borrow.mutable && borrow.owner.overlaps(&read.owner) && borrow.last_use.start() >= state.current_statement
        });
    if changed {
        check_borrow_conflict(span, &read, state, reporter);
    }
}

/// Going through a borrow that the local `place` starts from needs that local
/// to be free too: a closure may hold a borrow of the binding itself.
fn check_reborrow_conflict(place: &Expr, mutable: bool, span: Span, state: &OwnershipState, reporter: &mut Reporter) {
    let Some(root) = place_root(place) else { return };
    let reborrows = state
        .get(root)
        .is_some_and(|binding| !binding.borrows.is_empty() && !holds_by_value(binding) && !lends_exclusively(binding));
    if reborrows && let Some(mut borrow) = held_place(root, state) {
        borrow.mutable = mutable;
        check_borrow_conflict(span, &borrow, state, reporter);
    }
}

fn check_local_use(binding: &BindingState, span: Span, reporter: &mut Reporter) {
    if let Some(moved_at) = binding.moved_at {
        reporter.push(
            Diagnostic::error("PACO-E0501", span, format!("use of moved value `{}`", binding.name))
                .with_secondary(moved_at, "value moved here"),
        );
    }
}

/// Moves the value out of local `id` at `span`.
fn consume_local(id: LocalId, span: Span, state: &mut OwnershipState, reporter: &mut Reporter) {
    let Some(binding) = state.binding_by_id(Some(id)) else {
        return;
    };
    check_local_use(binding, span, reporter);
    let owner = Owner::local(Some(id), binding.name.clone());
    let called = || state.called.iter().find(|called| called.owner.overlaps(&owner));
    if let Some(existing) = active_borrows_of(&owner, state).map(|(_, borrow)| borrow).next().or_else(called) {
        reporter.push(with_borrow_labels(
            Diagnostic::error("PACO-E0606", span, format!("cannot move `{}` while it is borrowed", owner.name)),
            existing,
            state,
        ));
    }
    if let Some(binding) = state.binding_by_id_mut(Some(id))
        && !binding.copy
    {
        binding.moved_at = Some(span);
        binding.maybe_kept = false;
        binding.move_count += 1;
    }
}

fn merge_many_branch_states(before: &OwnershipState, branches: &[OwnershipState], target: &mut OwnershipState) {
    if branches.is_empty() {
        return;
    }
    for scope_index in 0..before.scopes.len() {
        for name in before.scopes[scope_index].keys() {
            let max_move_count = branches
                .iter()
                .filter_map(|branch| {
                    branch.scopes.get(scope_index).and_then(|scope| scope.get(name)).map(|binding| binding.move_count)
                })
                .max();
            if let Some(max_move_count) = max_move_count
                && let Some(binding) = target.scopes.get_mut(scope_index).and_then(|scope| scope.get_mut(name))
            {
                binding.move_count = max_move_count;
            }
        }
    }

    let reachable_branches: Vec<_> = branches.iter().filter(|branch| branch.reachable).collect();
    if reachable_branches.is_empty() {
        target.reachable = false;
        return;
    }
    target.reachable = true;
    // A binding moved on only some paths counts as moved after the merge
    // (spec §3, "Drop"): codegen's per-local drop flag frees it on the
    // paths that kept it.
    for scope_index in 0..before.scopes.len() {
        for name in before.scopes[scope_index].keys() {
            let moved_at = reachable_branches.iter().find_map(|branch| {
                branch.scopes.get(scope_index).and_then(|scope| scope.get(name)).and_then(|binding| binding.moved_at)
            });
            if let Some(binding) = target.scopes.get_mut(scope_index).and_then(|scope| scope.get_mut(name)) {
                binding.moved_at = moved_at;
                binding.maybe_kept = moved_at.is_some()
                    && reachable_branches
                        .iter()
                        .filter_map(|branch| branch.scopes.get(scope_index)?.get(name))
                        .any(|kept| kept.moved_at.is_none() || kept.maybe_kept);
                // What it borrows on any path, it may borrow after the merge.
                let mut borrows: Vec<BorrowBinding> = Vec::new();
                for branch in &reachable_branches {
                    let held = branch.scopes.get(scope_index).and_then(|scope| scope.get(name));
                    for borrow in held.into_iter().flat_map(|held| &held.borrows) {
                        if !holds_borrow(&borrows, borrow) {
                            borrows.push(borrow.clone());
                        }
                    }
                }
                binding.borrows = borrows;
            }
        }
    }
}

fn merge_branch_states(
    before: &OwnershipState,
    left: &OwnershipState,
    right: &OwnershipState,
    target: &mut OwnershipState,
) {
    merge_many_branch_states(before, &[left.clone(), right.clone()], target);
}

/// Defines what `pattern` names in a value of type `ty`. Behind a borrow, each
/// name is bound to a borrow of its part.
fn bind_pattern(pattern: &Pat, copy: bool, ty: Option<Ty>, program: &Program, state: &mut OwnershipState) {
    let whole = ty.clone();
    let mut ty = ty;
    let mut borrowed: Option<bool> = None;
    if matches!(pattern, Pat::Tuple(..) | Pat::Struct { .. } | Pat::Enum { .. }) {
        while let Some(Ty::Borrow { mutable, ty: referent, .. }) = ty {
            borrowed = Some(mutable && borrowed.unwrap_or(true));
            ty = Some(*referent);
        }
    }
    let part = |ty: Option<Ty>| match borrowed {
        Some(mutable) => ty.map(|ty| borrow_ty(ty, mutable)),
        None => ty,
    };
    let copy = borrowed.map_or(copy, |mutable| !mutable);
    match pattern {
        Pat::Ident(..) => state.define(pattern, copy, ty),
        Pat::Binding { pattern: inner, .. } => {
            state.define(pattern, copy, ty.clone());
            bind_pattern(inner, copy, ty, program, state);
        }
        Pat::Tuple(fields, _) => {
            let field_tys = match ty.as_ref() {
                Some(Ty::Tuple(items, _)) => items.clone(),
                _ => Vec::new(),
            };
            for (index, field) in fields.iter().enumerate() {
                let field_ty = part(field_tys.get(index).cloned()).or_else(|| whole.clone());
                bind_pattern(
                    field,
                    field_ty.as_ref().map_or(copy, |ty| ty_is_copy(ty, &state.copy_names)),
                    field_ty,
                    program,
                    state,
                );
            }
        }
        Pat::Or(fields, _) => {
            for field in fields {
                bind_pattern(field, copy, ty.clone(), program, state);
            }
        }
        Pat::Struct { path, fields, .. } => {
            let variant_tys = variant_tys_from_pattern(path, ty.as_ref(), program);
            for (name, field) in fields {
                let field_ty = match variant_field_index(path, name, program) {
                    Some(index) => variant_tys.get(index).cloned(),
                    None => ty.as_ref().and_then(|ty| field_ty_from_type(ty, name, program)),
                };
                let field_ty = part(field_ty).or_else(|| whole.clone());
                bind_pattern(
                    field,
                    field_ty.as_ref().map_or(copy, |ty| ty_is_copy(ty, &state.copy_names)),
                    field_ty,
                    program,
                    state,
                );
            }
        }
        Pat::Enum { path, fields, .. } => {
            let field_tys = variant_tys_from_pattern(path, ty.as_ref(), program);
            for (index, field) in fields.iter().enumerate() {
                let field_ty = part(field_tys.get(index).cloned()).or_else(|| whole.clone());
                bind_pattern(
                    field,
                    field_ty.as_ref().map_or(copy, |ty| ty_is_copy(ty, &state.copy_names)),
                    field_ty,
                    program,
                    state,
                );
            }
        }
        Pat::Reference { pattern: inner, .. } => {
            // `&pat` binds what the borrow points to, as `match *e` does.
            let referent = match ty {
                Some(Ty::Borrow { ty, .. }) => Some(*ty),
                other => other,
            };
            let copy = referent.as_ref().map_or(copy, |ty| ty_is_copy(ty, &state.copy_names));
            bind_pattern(inner, copy, referent, program, state);
        }
        Pat::Range { .. } | Pat::Wildcard(_) | Pat::Literal(_, _) | Pat::Splice(..) => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn define_let_pattern(
    pattern: &Pat,
    borrow_checked_at_value: bool,
    copy: bool,
    ty: Option<Ty>,
    borrows: Vec<BorrowBinding>,
    program: &Program,
    state: &mut OwnershipState,
    reporter: &mut Reporter,
) {
    if let Pat::Ident(_, span) = pattern {
        for borrow in &borrows {
            if borrow.owner.is_temporary() || borrow.local_escape {
                let drop_span = state.binding_scope_span(borrow.owner.id).map(end_of_span);
                reporter.push(escaped_borrow(&borrow.owner.name, *span, drop_span));
                // One value may borrow several temporaries: say it once.
                if borrow.owner.is_temporary() {
                    break;
                }
            } else if !borrow_checked_at_value && borrow.created_at.start() >= state.current_statement {
                check_borrow_conflict(*span, borrow, state, reporter);
            }
        }
        state.define_with_borrows(pattern, copy, ty, borrows);
    } else {
        bind_destructuring_pattern(pattern, copy, ty, borrows, program, state);
        let mut ids = HashSet::new();
        collect_pattern_ids(pattern, &program.locals, &mut ids);
        let bound = ids.into_iter().filter_map(|id| state.binding_by_id(Some(id)));
        let mut held = bound.filter(|binding| binding.ty.as_ref().is_some_and(|ty| ty_may_hold_borrow(ty, program)));
        let temporary = held.find_map(|binding| binding.borrows.iter().find(|borrow| borrow.owner.is_temporary()));
        if let Some(borrow) = temporary {
            reporter.push(escaped_borrow(TEMPORARY_BORROW_OWNER, borrow.created_at, None));
        }
    }
}

fn bind_destructuring_pattern(
    pattern: &Pat,
    copy: bool,
    ty: Option<Ty>,
    borrows: Vec<BorrowBinding>,
    program: &Program,
    state: &mut OwnershipState,
) {
    let origins: Vec<BorrowOrigin> = borrows
        .into_iter()
        .map(|borrow| BorrowOrigin {
            owner: borrow.owner,
            mutable: borrow.mutable,
            created_at: borrow.created_at,
            local_escape: borrow.local_escape,
            field_path: None,
        })
        .collect();
    bind_pattern(pattern, copy, ty, program, state);
    bind_pattern_origins(pattern, &origins, program, state);
}

fn borrow_bindings(
    value: Option<&Expr>,
    pattern: &Pat,
    last_uses: &HashMap<LocalId, Span>,
    program: &Program,
    state: &OwnershipState,
) -> Vec<BorrowBinding> {
    let Some(value) = value else {
        return Vec::new();
    };
    let last_use = match pattern {
        Pat::Ident(..) => program
            .locals
            .pat(pattern)
            .and_then(|id| last_uses.get(&id).copied())
            .unwrap_or_else(|| Span::new_root(0, 0)),
        _ => Span::new_root(0, 0),
    };
    borrow_bindings_for_name(value, last_use, program, state)
}

fn borrow_bindings_for_name(
    value: &Expr,
    last_use: Span,
    program: &Program,
    state: &OwnershipState,
) -> Vec<BorrowBinding> {
    borrow_origins_from_expr(value, program, state)
        .into_iter()
        .map(|origin| BorrowBinding {
            owner: origin.owner,
            mutable: origin.mutable,
            created_at: origin.created_at,
            last_use,
            local_escape: origin.local_escape,
            field_path: origin.field_path,
        })
        .collect()
}

#[derive(Clone, Debug)]
struct BorrowOrigin {
    owner: Owner,
    mutable: bool,
    created_at: Span,
    local_escape: bool,
    field_path: Option<Vec<String>>,
}

fn borrow_origins_from_expr(expr: &Expr, program: &Program, state: &OwnershipState) -> Vec<BorrowOrigin> {
    match expr {
        Expr::Borrow { mutable, expr, span } => places::borrow_expr_origins(expr, *mutable, *span, program, state),
        Expr::Ident(..) => state
            .get(expr)
            .filter(|binding| {
                matches!(binding.ty, Some(Ty::Borrow { .. }))
                    || program
                        .expr_types
                        .get(expr)
                        .is_none_or(|ty| *ty == paco_types::Type::Unknown || program.type_may_hold(ty))
            })
            .map(|binding| {
                let held = binding.borrows.iter().map(|borrow| BorrowOrigin {
                    owner: borrow.owner.clone(),
                    mutable: borrow.mutable,
                    created_at: borrow.created_at,
                    local_escape: borrow.local_escape,
                    field_path: borrow.field_path.clone(),
                });
                held.chain(lenders::given_origin(binding, expr_span(expr), program, state)).collect()
            })
            .unwrap_or_default(),
        Expr::Call { callee, args, .. } if program.calls_value(expr) => {
            method_call_borrow_origins(expr, callee, ast::CALL_METHOD, args, program, state)
        }
        Expr::Call { callee, args, .. } => call_borrow_origins(expr, callee, args, program, state),
        Expr::MethodCall { receiver, method, args, .. } => {
            method_call_borrow_origins(expr, receiver, method, args, program, state)
        }
        Expr::Block(block) | Expr::Unsafe(block, _) => borrow_origins_from_block(block, program, state),
        Expr::Try { expr: inner, .. } => try_origins(expr, inner, program, state),
        Expr::Select { arms, default, .. } => arms
            .iter()
            .map(|arm| &arm.body)
            .chain(default)
            .flat_map(|body| borrow_origins_from_block(body, program, state))
            .collect(),
        Expr::Binary { op, left, right, .. } => operator_origins(expr, *op, left, right, program, state),
        Expr::Field { .. } | Expr::Index { .. } | Expr::Unary { op: UnaryOp::Deref, .. } => {
            places::read_origins(expr, program, state)
        }
        Expr::StructLiteral { fields, .. } => fields
            .iter()
            .flat_map(|(field, value)| {
                borrow_origins_from_expr(value, program, state)
                    .into_iter()
                    .map(|origin| prefix_origin_field_path(origin, std::slice::from_ref(field)))
            })
            .collect(),
        Expr::Tuple(items, _) | Expr::Array(items, _) => {
            items.iter().flat_map(|item| borrow_origins_from_expr(item, program, state)).collect()
        }
        Expr::ArrayRepeat { value, .. } => borrow_origins_from_expr(value, program, state),
        Expr::Closure { body, is_move, .. } => closure_origins(expr, *is_move, body, program, state),
        Expr::Loop { body, span } => loop_origins(expr, *span, body, program, state),
        Expr::If { then_branch, else_branch, .. } => {
            let mut origins = borrow_origins_from_block(then_branch, program, state);
            if let Some(else_branch) = else_branch.as_deref() {
                origins.extend(borrow_origins_from_expr(else_branch, program, state));
            }
            origins
        }
        Expr::AssociatedCall { ty, function, args, .. } => {
            if let Some((receiver, args)) = program.trait_path_receiver(ty, args) {
                return method_call_borrow_origins(expr, receiver, function, args, program, state);
            }
            if let Some((_, signature)) = program.module_function(ty, function) {
                return signature_borrow_origins(expr, None, signature, args, program, state);
            }
            let Some(name) = type_name(ty) else {
                return Vec::new();
            };
            if program.variants.contains_key(&(name.clone(), function.clone())) {
                return args.iter().flat_map(|arg| borrow_origins_from_expr(arg, program, state)).collect();
            }
            match program.associated(ty, function) {
                Some(signature) => signature_borrow_origins(expr, None, signature, args, program, state),
                None => Vec::new(),
            }
        }
        Expr::Match { scrutinee, arms, .. } => arm_origins(scrutinee, arms, program, state),
        _ => Vec::new(),
    }
}

/// What the value of a `match` borrows, by way of any arm.
fn arm_origins(
    scrutinee: &Expr,
    arms: &[ast::MatchArm],
    program: &Program,
    state: &OwnershipState,
) -> Vec<BorrowOrigin> {
    let scrutinee_origins = match_origins(scrutinee, program, state);
    let (scrutinee_ty, _) = match_subject(scrutinee, program, state);
    arms.iter()
        .flat_map(|arm| {
            let mut arm_state = state.clone();
            arm_state.push_scope(expr_span(&arm.body));
            bind_pattern(&arm.pattern, false, scrutinee_ty.clone(), program, &mut arm_state);
            bind_pattern_origins(&arm.pattern, &scrutinee_origins, program, &mut arm_state);
            let mut origins = borrow_origins_from_expr(&arm.body, program, &arm_state);
            let bound = arm_state.scopes.last().expect("this arm's scope was pushed above");
            for origin in &mut origins {
                origin.local_escape |=
                    !origin.owner.is_referent() && origin.owner.id.is_some_and(|id| bound.contains_key(&id));
            }
            origins
        })
        .collect()
}

/// What `inner?` takes out holds what the `Result` or `Option` did.
fn try_origins(expr: &Expr, inner: &Expr, program: &Program, state: &OwnershipState) -> Vec<BorrowOrigin> {
    let holds = program.expr_types.get(expr).is_none_or(|ty| program.type_may_hold(ty));
    if holds { borrow_origins_from_expr(inner, program, state) } else { Vec::new() }
}

/// An overloaded operator gives what its method returns.
fn operator_origins(
    expr: &Expr,
    op: paco_syntax::ast::BinaryOp,
    left: &Expr,
    right: &Expr,
    program: &Program,
    state: &OwnershipState,
) -> Vec<BorrowOrigin> {
    let Some(method) = operator_method(op) else { return Vec::new() };
    method_call_borrow_origins(expr, left, method, std::slice::from_ref(right), program, state)
}

fn call_borrow_origins(
    expr: &Expr,
    callee: &Expr,
    args: &[Expr],
    program: &Program,
    state: &OwnershipState,
) -> Vec<BorrowOrigin> {
    let Expr::Ident(function_name, _) = callee else {
        return value_call_origins(expr, callee, args, program, state);
    };
    if state.get(callee).is_some() {
        return value_call_origins(expr, callee, args, program, state);
    }
    if is_variant_constructor(function_name, program) {
        return args.iter().flat_map(|arg| borrow_origins_from_expr(arg, program, state)).collect();
    }
    let Some(signature) = program.functions.get(function_name) else {
        return Vec::new();
    };
    signature_borrow_origins(expr, None, signature, args, program, state)
}

fn method_call_borrow_origins(
    expr: &Expr,
    receiver: &Expr,
    method: &str,
    args: &[Expr],
    program: &Program,
    state: &OwnershipState,
) -> Vec<BorrowOrigin> {
    let Some(signature) = method_signature(receiver, method, program, state) else {
        // A tuple's clone holds the borrows the tuple does.
        return if method == "clone" && is_native_method(receiver, method, program) {
            borrow_origins_from_expr(receiver, program, state)
        } else {
            Vec::new()
        };
    };
    let mut origins = signature_borrow_origins(expr, Some((receiver, method)), signature, args, program, state);
    if method == "join" {
        scopes::leave_scopes(&mut origins, state);
    }
    origins
}

/// What the result of `call` borrows, by the signature of what it calls.
fn signature_borrow_origins(
    call: &Expr,
    receiver: Option<(&Expr, &str)>,
    signature: &FunctionSignature,
    args: &[Expr],
    program: &Program,
    state: &OwnershipState,
) -> Vec<BorrowOrigin> {
    let Some(return_ty) = &signature.return_ty else { return Vec::new() };
    let mut lenders = lenders::lenders(&signature.params, return_ty, receiver.is_some(), program);
    let mut origins = match return_ty {
        Ty::Borrow { mutable, .. } => {
            let receiver = receiver.map(|(receiver, _)| receiver);
            borrow_origins_from_params(&signature.params, &lenders, args, receiver, *mutable, program, state)
        }
        _ => {
            // A generator keeps all its `iter fn` was given, whatever its items
            // borrow.
            if expr_ty(call, program, state).is_some_and(|ty| ty_is_generator(&ty, program)) {
                lenders.fill(true);
            }
            held_borrow_origins(call, receiver, signature, &lenders, args, program, state)
        }
    };
    let checked = program.expr_types.get(call).and_then(|ty| type_to_ty(ty, expr_span(call)));
    if !origins.is_empty()
        && let Some(holder) = checked.or_else(|| expr_ty(call, program, state))
    {
        origins.retain(|origin| program.has_room_for_borrow_of(&holder, &origin.owner, state));
    }
    origins
}

fn held_borrow_origins(
    call: &Expr,
    receiver: Option<(&Expr, &str)>,
    signature: &FunctionSignature,
    lenders: &[bool],
    args: &[Expr],
    program: &Program,
    state: &OwnershipState,
) -> Vec<BorrowOrigin> {
    let checked = program.expr_types.get(call);
    let may_hold = match expr_ty(call, program, state) {
        // A declared type may name a parameter (`collect` returns its `C`),
        // where the checked one says what it is.
        Some(ty) => ty_may_hold_borrow(&ty, program) || checked.is_some_and(|ty| program.type_holds(ty)),
        None => checked.is_some_and(|ty| program.type_may_hold(ty)),
    };
    if !may_hold {
        return Vec::new();
    }
    let lent_self = receiver.filter(|_| lenders.first() == Some(&true));
    let mut origins = lent_self.map_or_else(Vec::new, |(receiver, method)| {
        // A method that takes `self` keeps a `&mut` receiver as an argument is.
        let mut origins = if program.takes_borrow_as_self(receiver, method) {
            kept_origins(receiver, program, state)
        } else {
            borrow_origins_from_expr(receiver, program, state)
        };
        // `&self` lends the `&mut` a receiver is or holds as shared, unless the
        // result may give it back, as a lock's guard does.
        if matches!(signature.params.first(), Some(Ty::Borrow { mutable: false, .. }))
            && expr_ty(call, program, state).is_some_and(|ty| !ty_may_hold_mutable_borrow(&ty, program))
        {
            origins.iter_mut().for_each(|origin| origin.mutable = false);
        }
        origins.extend(lent_by_receiver(receiver, method, signature, program, state));
        origins
    });
    let arg_lenders = lenders.get(usize::from(receiver.is_some())..).unwrap_or_default();
    for (_, arg) in arg_lenders.iter().zip(args).filter(|(lent, _)| **lent) {
        origins.extend(kept_origins(arg, program, state));
    }
    origins
}

/// The borrow of the receiver itself that `receiver.method()` returns inside
/// another value, as `Vec::get` does in its `Option<&T>`. None when the result
/// holds a borrow only through a type argument (`Vec<&T>::pop`), and none for
/// an iterator whose items are detached: they borrow what it borrows.
fn lent_by_receiver(
    receiver: &Expr,
    method: &str,
    signature: &FunctionSignature,
    program: &Program,
    state: &OwnershipState,
) -> Vec<BorrowOrigin> {
    let (Some(Ty::Borrow { .. }), Some(return_ty)) = (signature.params.first(), &signature.return_ty) else {
        return Vec::new();
    };
    let receiver_ty = expr_ty(receiver, program, state);
    let iterator = || receiver_ty.as_ref().and_then(type_name).or_else(|| typed_type_name(receiver, program));
    let iterator = (method == "next").then(iterator).flatten();
    // Its `T` is what the body lends from the generator itself.
    let lends_item = iterator.as_deref() == Some(LENDING_GENERATOR);
    let item = lends_item.then(|| method_call_ty(receiver, method, &[], program, state)).flatten();
    let return_ty = item.as_ref().unwrap_or(return_ty);
    if !lends_item && !ty_may_hold_borrow(return_ty, program)
        || iterator.is_some_and(|name| program.detached.contains(&name))
    {
        return Vec::new();
    }
    if let Some(origins) = places::origins_behind_receiver(receiver, program, state) {
        return origins;
    }
    // A generator holds the receiver as its method took it.
    let takes_mut = matches!(signature.params.first(), Some(Ty::Borrow { mutable: true, .. }));
    let mutable = ty_may_hold_mutable_borrow(return_ty, program)
        || takes_mut && ty_reaches(return_ty, program, &|ty| ty_is_generator(ty, program));
    let owners = match (place_root(receiver), receiver_ty) {
        // `for x in &xs` is `(&xs).iter()`: a borrow even where the type of
        // `xs` is not known here.
        (None, _) if matches!(receiver, Expr::Borrow { expr, .. } if place_root(expr).is_some()) => Vec::new(),
        (None, _) if !takes_mut && is_static_string(receiver, program, state) => Vec::new(),
        (None, _) => vec![(Owner::temporary(), mutable)],
        (Some(root), _) if places::is_reference(root, program, state) => {
            places::owners_behind(receiver, borrow_owners(receiver, mutable, state), program, state)
        }
        (Some(_), _) => state.place(receiver).map(|owner| (owner, mutable)).into_iter().collect(),
    };
    owners
        .into_iter()
        .map(|(owner, mutable)| BorrowOrigin {
            owner,
            mutable,
            created_at: expr_span(receiver),
            local_escape: false,
            field_path: None,
        })
        .collect()
}

/// What the value of `block` borrows. A block that wasn't checked yet is read
/// for its `let`s only: what its statements store in a local is not seen.
fn borrow_origins_from_block(block: &Block, program: &Program, state: &OwnershipState) -> Vec<BorrowOrigin> {
    if let Some(origins) = program.block_origins.borrow().get(block) {
        return origins.clone();
    }
    let mut local_state = state.clone();
    local_state.push_scope(block.span);
    let last_uses = block_last_uses(block, &program.locals);
    for statement in &block.stmts {
        local_state.current_statement = statement_position(statement);
        let Stmt::Let(statement) = statement else {
            continue;
        };
        if let Some(value) = &statement.value {
            declare_envs(value, program, &mut local_state);
        }
        let binding_ty = statement
            .ty
            .clone()
            .or_else(|| statement.value.as_ref().and_then(|expr| value_ty(expr, program, &local_state)));
        let copy = binding_ty.as_ref().map_or_else(
            || statement.value.as_ref().is_some_and(|expr| expr_is_copy(expr, program, &local_state)),
            |ty| ty_is_copy(ty, &local_state.copy_names),
        );
        let borrows = borrow_bindings(statement.value.as_ref(), &statement.pattern, &last_uses, program, &local_state);
        define_pattern_for_origin(&statement.pattern, copy, binding_ty, borrows, program, &mut local_state);
    }
    if let Some(tail) = &block.tail {
        declare_envs(tail, program, &mut local_state);
    }
    let mut origins =
        block.tail.as_deref().map(|tail| borrow_origins_from_expr(tail, program, &local_state)).unwrap_or_default();
    for origin in &mut origins {
        if !origin.owner.is_temporary()
            && !origin.owner.is_referent()
            && state.binding_by_id(origin.owner.id).is_none()
            && local_state.binding_by_id(origin.owner.id).is_some()
        {
            origin.local_escape = true;
        }
    }
    origins
}

fn define_pattern_for_origin(
    pattern: &Pat,
    copy: bool,
    ty: Option<Ty>,
    borrows: Vec<BorrowBinding>,
    program: &Program,
    state: &mut OwnershipState,
) {
    if let Pat::Ident(..) = pattern {
        state.define_with_borrows(pattern, copy, ty, borrows);
    } else {
        bind_destructuring_pattern(pattern, copy, ty, borrows, program, state);
    }
}

fn borrow_origins_from_params(
    params: &[Ty],
    lenders: &[bool],
    args: &[Expr],
    receiver: Option<&Expr>,
    returned_mutable: bool,
    program: &Program,
    state: &OwnershipState,
) -> Vec<BorrowOrigin> {
    let mut origins = Vec::new();
    for (index, param_ty) in params.iter().enumerate().filter(|(index, _)| lenders[*index]) {
        let borrows_receiver = index == 0 && matches!(param_ty, Ty::Borrow { .. });
        let param_origins = if borrows_receiver && receiver.is_some() {
            receiver
                .map(|receiver| {
                    let span = expr_span(receiver);
                    places::receiver_borrow_origins(receiver, returned_mutable, span, program, state)
                })
                .unwrap_or_default()
        } else {
            let arg = match receiver {
                Some(receiver) if index == 0 => Some(receiver),
                Some(_) => args.get(index - 1),
                None => args.get(index),
            };
            arg.map(|arg| {
                borrow_origins_from_expr(arg, program, state)
                    .into_iter()
                    .chain(lent_referents(arg, returned_mutable, program, state))
                    .map(|origin| BorrowOrigin {
                        owner: origin.owner,
                        mutable: returned_mutable,
                        created_at: origin.created_at,
                        local_escape: origin.local_escape,
                        field_path: None,
                    })
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default()
        };
        origins.extend(param_origins);
    }
    origins
}

fn temporary_borrow_bindings(mutable: bool, expr: &Expr, span: Span, state: &OwnershipState) -> Vec<BorrowBinding> {
    conflicting_owners(expr, mutable, state)
        .into_iter()
        .map(|(owner, mutable)| BorrowBinding {
            owner,
            mutable,
            created_at: span,
            last_use: forever_span(),
            local_escape: false,
            field_path: None,
        })
        .collect()
}

fn borrow_owners_or_temporary(
    expr: &Expr,
    mutable: bool,
    program: &Program,
    state: &OwnershipState,
) -> Vec<(Owner, bool)> {
    let owners = borrow_owners(expr, mutable, state);
    // A constant is written like a local, but each use makes a new value.
    let is_const = place_root(expr).is_some_and(|root| {
        state.id(root).is_none() && !matches!(program.expr_types.get(root), None | Some(paco_types::Type::Fn(..)))
    });
    if !owners.is_empty() && !is_const {
        owners
    } else if place_root(expr).is_some_and(|root| state.get(root).is_some())
        || !mutable && is_static_string(expr, program, state)
        || matches!(program.expr_types.get(expr), Some(paco_types::Type::Never))
    {
        Vec::new()
    } else {
        vec![(Owner::temporary(), mutable)]
    }
}

/// Whether `expr` is a string literal or a constant that is one, which lives
/// as long as the program.
fn is_static_string(expr: &Expr, program: &Program, state: &OwnershipState) -> bool {
    let is_string = || matches!(program.expr_types.get(expr), Some(paco_types::Type::String));
    match expr {
        Expr::Literal(Literal::String(_), _) => true,
        Expr::Ident(..) => state.get(expr).is_none() && is_string(),
        _ => program.string_consts.contains(expr),
    }
}

/// The last use of the local `expr` in any enclosing block: one assigned in an
/// inner block may be used after it.
fn current_last_use(expr: &Expr, state: &OwnershipState) -> Span {
    state.id(expr).map_or_else(|| Span::new_root(0, 0), |id| last_use_of(id, state))
}

fn last_use_of(id: LocalId, state: &OwnershipState) -> Span {
    let uses = state.last_uses.iter().filter_map(|uses| uses.get(&id).copied());
    uses.max_by_key(|span| span.start()).unwrap_or_else(|| Span::new_root(0, 0))
}

fn target_identifier(expr: &Expr) -> Option<&Expr> {
    match expr {
        Expr::Ident(..) => Some(expr),
        _ => None,
    }
}

fn prefix_origin_field_path(mut origin: BorrowOrigin, prefix: &[String]) -> BorrowOrigin {
    let mut field_path = prefix.to_vec();
    if let Some(existing) = origin.field_path.take() {
        field_path.extend(existing);
    }
    origin.field_path = Some(field_path);
    origin
}

fn prefix_borrow_field_path(mut borrow: BorrowBinding, prefix: &[String]) -> BorrowBinding {
    let mut field_path = prefix.to_vec();
    if let Some(existing) = borrow.field_path.take() {
        field_path.extend(existing);
    }
    borrow.field_path = Some(field_path);
    borrow
}

fn borrow_field_path_starts_with(borrow: &BorrowBinding, prefix: &[String]) -> bool {
    borrow.field_path.as_ref().is_some_and(|field_path| field_path.starts_with(prefix))
}

fn place_field_path(expr: &Expr) -> Option<Vec<String>> {
    match expr {
        Expr::Ident(_, _) => Some(Vec::new()),
        Expr::Field { base, field, .. } => {
            let mut path = place_field_path(base)?;
            path.push(field.clone());
            Some(path)
        }
        _ => None,
    }
}

/// Reborrowing through a reference reaches the owners of what it borrows, but
/// never more mutably than the held borrow itself. Those are borrowed whole,
/// since the reference may point to any part of them. A value that only holds
/// borrows, such as an iterator, is an owner too.
fn borrow_owners(expr: &Expr, mutable: bool, state: &OwnershipState) -> Vec<(Owner, bool)> {
    let Some(root) = place_root(expr) else {
        return Vec::new();
    };
    let own = state.place(expr).map(|owner| (owner, mutable));
    let Some(binding) = state.get(root).filter(|binding| !binding.borrows.is_empty()) else {
        return own.into_iter().collect();
    };
    let via = lends_exclusively(binding).then_some(binding.id);
    let held = binding.borrows.iter().map(|borrow| {
        let mut owner = borrow.owner.clone();
        // What `binding` itself went through stays as it is.
        if via.is_some() && !owner.is_referent() {
            owner.via = via;
        }
        (owner, mutable && borrow.mutable)
    });
    if holds_by_value(binding) {
        own.into_iter().chain(held).collect()
    } else if via.is_some() {
        own.map(|(owner, mutable)| (Owner { via, ..owner }, mutable)).into_iter().chain(held).collect()
    } else {
        held.collect()
    }
}

/// Whether `binding` is a `&mut` to something borrowed here: a borrow through
/// it keeps it from being used, as a borrow of a local does.
fn lends_exclusively(binding: &BindingState) -> bool {
    !holds_by_value(binding) && binding.borrows.iter().any(|borrow| borrow.mutable)
}

/// The owners a borrow of `expr` may conflict over: `borrow_owners`, without
/// what a value or a `&mut` holds, whose own borrows are what keeps those
/// owners busy.
fn conflicting_owners(expr: &Expr, mutable: bool, state: &OwnershipState) -> Vec<(Owner, bool)> {
    let mut owners = borrow_owners(expr, mutable, state);
    if place_root(expr)
        .and_then(|root| state.get(root))
        .is_some_and(|binding| holds_by_value(binding) || lends_exclusively(binding))
    {
        owners.truncate(1);
    }
    owners
}

/// The locals whose `&mut` a borrow of `owner` went through, the last first.
/// Their own borrows are what the new one was made from.
fn reached_through(owner: &Owner, state: &OwnershipState) -> Vec<LocalId> {
    let mut through: Vec<LocalId> = owner.via.into_iter().collect();
    let mut index = 0;
    while let Some(id) = through.get(index).copied() {
        index += 1;
        for borrow in state.binding_by_id(Some(id)).map_or(&[][..], |binding| &binding.borrows) {
            if let Some(via) = borrow.owner.via.filter(|via| !through.contains(via)) {
                through.push(via);
            }
        }
    }
    through
}

/// What a value holds once a call has kept `arg` in it: the borrows of `arg`
/// and, when it is a `&mut` variable, the use of that variable.
fn kept_origins(arg: &Expr, program: &Program, state: &OwnershipState) -> Vec<BorrowOrigin> {
    let mut origins = borrow_origins_from_expr(arg, program, state);
    origins.extend(lent_referents(arg, true, program, state));
    origins
}

/// `lent_referent` of each place that `arg` can give: of every branch, when it
/// is an `if`, a `match` or a block.
fn lent_referents(arg: &Expr, mutable: bool, program: &Program, state: &OwnershipState) -> Vec<BorrowOrigin> {
    let tail = |block: &Block| {
        block.tail.as_deref().map_or_else(Vec::new, |tail| lent_referents(tail, mutable, program, state))
    };
    match arg {
        Expr::Block(block) | Expr::Unsafe(block, _) => tail(block),
        Expr::If { then_branch, else_branch, .. } => {
            let mut origins = tail(then_branch);
            if let Some(other) = else_branch {
                origins.extend(lent_referents(other, mutable, program, state));
            }
            origins
        }
        Expr::Match { arms, .. } => {
            arms.iter().flat_map(|arm| lent_referents(&arm.body, mutable, program, state)).collect()
        }
        Expr::Select { arms, default, .. } => arms.iter().map(|arm| &arm.body).chain(default).flat_map(tail).collect(),
        _ => lent_referent(arg, mutable, program, state).into_iter().collect(),
    }
}

/// What a call borrows of the referent when it is passed `arg`, a place that
/// is a `&mut`: the place can't be used while the call's result is.
fn lent_referent(arg: &Expr, mutable: bool, program: &Program, state: &OwnershipState) -> Option<BorrowOrigin> {
    place_root(arg).and_then(|root| state.get(root))?;
    if !is_unique_borrow(arg, program, state) {
        return None;
    }
    let mut owner = state.place(arg)?;
    owner.via = owner.id;
    Some(BorrowOrigin { owner, mutable, created_at: expr_span(arg), local_escape: false, field_path: None })
}

/// Whether the borrows of `binding` are held in it, or in what it points to,
/// and not what it points to itself.
fn holds_by_value(binding: &BindingState) -> bool {
    binding.ty.as_ref().is_some_and(|ty| !matches!(ty, Ty::Borrow { .. })) || binding_is_reference(binding)
}

fn check_borrow_conflict(span: Span, new_borrow: &BorrowBinding, state: &OwnershipState, reporter: &mut Reporter) {
    if was_checked_at_via(&new_borrow.owner, state) {
        return;
    }
    let through = reached_through(&new_borrow.owner, state);
    let holders = state.scopes.iter().flat_map(|scope| scope.values());
    let lenders: Vec<&BorrowBinding> =
        holders.filter(|holder| through.contains(&holder.id)).flat_map(|holder| &holder.borrows).collect();
    if let Some((holder, existing)) = active_borrows_of(&new_borrow.owner, state).find(|(_, existing)| {
        (new_borrow.mutable || existing.mutable) && !lenders.iter().any(|lender| std::ptr::eq(*lender, *existing))
    }) {
        let holder = scopes::holder_name(holder);
        reporter.push(with_borrow_labels(
            Diagnostic::error(
                "PACO-E0604",
                span,
                format!(
                    "cannot borrow `{}` as {} because it is already borrowed by {holder}",
                    new_borrow.owner.place(),
                    if new_borrow.mutable { "mutable" } else { "shared" },
                ),
            ),
            existing,
            state,
        ));
    }
}

/// Whether `owner` is reached through a live `&mut` that keeps it from being
/// used in any other way. What that `&mut` conflicts with was reported when it
/// was made, and what it lent is found in the borrows of its own referent.
fn was_checked_at_via(owner: &Owner, state: &OwnershipState) -> bool {
    owner.id != owner.via
        && state
            .binding_by_id(owner.via)
            .is_some_and(|via| via.borrows.iter().any(|held| held.mutable && held.owner.id == owner.id))
}

fn with_borrow_labels(diagnostic: Diagnostic, borrow: &BorrowBinding, state: &OwnershipState) -> Diagnostic {
    let diagnostic = diagnostic.with_secondary(borrow.created_at, "first borrow is here");
    let dropped = state
        .scopes
        .iter()
        .flat_map(|scope| scope.values())
        .find(|holder| holder.drop_uses && holder.borrows.iter().any(|held| std::ptr::eq(held, borrow)));
    if let Some(holder) = dropped {
        let name = &holder.name;
        diagnostic.with_secondary(borrow.last_use, format!("the `drop` of `{name}` runs here and may use the borrow"))
    } else if borrow.last_use.start() != 0 && borrow.last_use.start() != usize::MAX {
        diagnostic.with_secondary(borrow.last_use, "borrow is still used here")
    } else {
        diagnostic
    }
}

fn check_assignment_while_borrowed(place: &Expr, span: Span, state: &OwnershipState, reporter: &mut Reporter) {
    let Some(owner) = state.place(place) else { return };
    let called = || state.called.iter().find(|called| called.owner.overlaps(&owner));
    if let Some(existing) = active_borrows_of(&owner, state).map(|(_, borrow)| borrow).next().or_else(called) {
        reporter.push(with_borrow_labels(
            Diagnostic::error("PACO-E0607", span, format!("cannot assign to `{}` while it is borrowed", owner.place())),
            existing,
            state,
        ));
    }
}

fn root_place_name(expr: &Expr) -> Option<&Expr> {
    match expr {
        Expr::Ident(..) => Some(expr),
        Expr::Field { base, .. } => root_place_name(base),
        _ => None,
    }
}

/// The call that `expr`, a place such as `*f(x)` or `f(x).field[i]`, starts from.
fn place_source(expr: &Expr) -> Option<&Expr> {
    match expr {
        Expr::Field { base, .. } | Expr::Index { base, .. } => place_source(base),
        Expr::Unary { op: paco_syntax::ast::UnaryOp::Deref, expr, .. } => place_source(expr),
        Expr::Call { .. } | Expr::MethodCall { .. } | Expr::AssociatedCall { .. } => Some(expr),
        _ => None,
    }
}

/// Live borrows that overlap `owner`, each with the name of the binding holding it.
fn active_borrows_of<'a>(
    owner: &'a Owner,
    state: &'a OwnershipState,
) -> impl Iterator<Item = (&'a str, &'a BorrowBinding)> {
    state
        .scopes
        .iter()
        .flat_map(|scope| scope.values())
        .filter(|binding| !binding.is_released(state.current_statement))
        .flat_map(|binding| binding.borrows.iter().map(|borrow| (binding.name.as_str(), borrow)))
        .chain(state.temporary_borrows.iter().map(|borrow| (TEMPORARY_BORROW_OWNER, borrow)))
        .filter(move |(_, borrow)| borrow.owner.overlaps(owner) && borrow.last_use.start() >= state.current_statement)
}

fn block_last_uses(block: &Block, locals: &Locals) -> HashMap<LocalId, Span> {
    let mut uses = HashMap::new();
    for statement in &block.stmts {
        collect_statement_uses(statement, locals, &mut uses);
    }
    if let Some(tail) = &block.tail {
        collect_expr_uses(tail, locals, &mut uses);
    }
    uses
}

fn statement_position(statement: &Stmt) -> usize {
    match statement {
        Stmt::Let(statement) => statement.span.start(),
        Stmt::Expr(expr) => expr_span(expr).start(),
        Stmt::Item(_) => 0,
    }
}

fn collect_statement_uses(statement: &Stmt, locals: &Locals, uses: &mut HashMap<LocalId, Span>) {
    match statement {
        Stmt::Let(statement) => {
            if let Some(value) = &statement.value {
                collect_expr_uses(value, locals, uses);
            }
        }
        Stmt::Expr(expr) => collect_expr_uses(expr, locals, uses),
        Stmt::Item(_) => {}
    }
}

/// A value of `expr`'s type crossing into another task: `Some(true)` when it
/// is a borrow, `Some(false)` when it holds one, `None` when it holds none.
fn bare_reference(expr: &Expr, program: &Program, state: &OwnershipState) -> Option<bool> {
    // A generator has an error of its own.
    if let Some(paco_types::Type::Struct(name, _)) = program.expr_types.get(expr)
        && [GENERATOR, LENDING_GENERATOR].contains(&name.as_str())
    {
        return None;
    }
    if let Some(ty) = program.expr_types.get(expr) {
        return type_holds_borrow(ty, program).then_some(matches!(ty, paco_types::Type::Borrow { .. }));
    }
    let ty = expr_ty(expr, program, state)?;
    ty_holds_borrow(&ty, program, &mut HashSet::new()).then_some(matches!(ty, Ty::Borrow { .. }))
}

fn type_holds_borrow(ty: &paco_types::Type, program: &Program) -> bool {
    use paco_types::Type;
    match ty {
        Type::Borrow { .. } => true,
        Type::Tuple(items) | Type::Array(items) => items.iter().any(|item| type_holds_borrow(item, program)),
        Type::Slice(item) => type_holds_borrow(item, program),
        Type::Struct(name, args) | Type::Enum(name, args) => {
            args.iter().any(|arg| type_holds_borrow(arg, program))
                || named_type_holds_borrow(name, program, &mut HashSet::new())
        }
        _ => false,
    }
}

fn ty_holds_borrow(ty: &Ty, program: &Program, seen: &mut HashSet<String>) -> bool {
    match ty {
        Ty::Borrow { .. } => true,
        Ty::Tuple(items, _) => items.iter().any(|item| ty_holds_borrow(item, program, seen)),
        Ty::Slice(item, _) => ty_holds_borrow(item, program, seen),
        Ty::Array(args, _) => ty_holds_borrow(&args[0], program, seen),
        Ty::Path(path, _) => named_type_holds_borrow(&path.join("::"), program, seen),
        Ty::Generic { path, args, .. } => {
            args.iter().any(|arg| ty_holds_borrow(arg, program, seen))
                || named_type_holds_borrow(&path.join("::"), program, seen)
        }
        _ => false,
    }
}

/// Whether a field of struct `name`, or of a variant of enum `name`, is
/// declared with a borrow. A type parameter's argument is checked by the
/// caller; `seen` stops a recursive type.
fn named_type_holds_borrow(name: &str, program: &Program, seen: &mut HashSet<String>) -> bool {
    if !seen.insert(name.to_string()) {
        return false;
    }
    let fields = program.fields.iter().filter(|((owner, _), _)| owner == name).map(|(_, ty)| ty);
    let variants = program.variants.iter().filter(|((owner, _), _)| owner == name).flat_map(|(_, tys)| tys);
    fields.chain(variants).any(|ty| ty_holds_borrow(ty, program, seen))
}

fn collect_expr_uses(expr: &Expr, locals: &Locals, uses: &mut HashMap<LocalId, Span>) {
    match expr {
        Expr::Ident(_, span) => {
            if let Some(id) = locals.expr(expr) {
                uses.insert(id, *span);
            }
        }
        Expr::Block(block) | Expr::Unsafe(block, _) => collect_block_uses(block, locals, uses),
        Expr::Loop { body, span } => {
            collect_loop_uses(*span, uses, |uses| collect_block_uses(body, locals, uses));
        }
        Expr::If {
            condition,
            then_branch,
            else_branch,
            ..
        } => {
            collect_expr_uses(condition, locals, uses);
            collect_block_uses(then_branch, locals, uses);
            if let Some(else_branch) = else_branch {
                collect_expr_uses(else_branch, locals, uses);
            }
        }
        Expr::While {
            condition, body, span
        } => collect_loop_uses(*span, uses, |uses| {
            collect_expr_uses(condition, locals, uses);
            collect_block_uses(body, locals, uses);
        }),
        Expr::Match {
            scrutinee, arms, ..
        } => {
            collect_expr_uses(scrutinee, locals, uses);
            for arm in arms {
                if let Some(guard) = &arm.guard {
                    collect_expr_uses(guard, locals, uses);
                }
                collect_expr_uses(&arm.body, locals, uses);
            }
        }
        Expr::Call { callee, args, .. } => {
            collect_expr_uses(callee, locals, uses);
            for arg in args {
                collect_expr_uses(arg, locals, uses);
            }
        }
        Expr::MethodCall { receiver, args, .. } => {
            collect_expr_uses(receiver, locals, uses);
            for arg in args {
                collect_expr_uses(arg, locals, uses);
            }
        }
        Expr::AssociatedCall { args, .. } => {
            for arg in args {
                collect_expr_uses(arg, locals, uses);
            }
        }
        Expr::StructLiteral { fields, .. } => {
            for (_, value) in fields {
                collect_expr_uses(value, locals, uses);
            }
        }
        Expr::Tuple(items, _) | Expr::Array(items, _) => {
            for item in items {
                collect_expr_uses(item, locals, uses);
            }
        }
        Expr::Binary { left, right, .. } => {
            collect_expr_uses(left, locals, uses);
            collect_expr_uses(right, locals, uses);
        }
        Expr::Unary { expr, .. }
        | Expr::Return(Some(expr), _)
        | Expr::Break(Some(expr), _)
        | Expr::Spawn { expr, .. }
        | Expr::Closure { body: expr, .. }
        | Expr::Comptime { expr, .. }
        | Expr::Yield(expr, _)
        | Expr::Borrow { expr, .. }
        | Expr::ArrayRepeat { value: expr, .. }
        | Expr::Try { expr, .. }
        | Expr::Cast { expr, .. } => collect_expr_uses(expr, locals, uses),
        Expr::Assign { target, value, .. } => {
            collect_expr_uses(target, locals, uses);
            collect_expr_uses(value, locals, uses);
        }
        Expr::Field { base, .. } => collect_expr_uses(base, locals, uses),
        Expr::Index { base, index, .. } => {
            collect_expr_uses(base, locals, uses);
            for index_expr in index {
                collect_expr_uses(index_expr, locals, uses);
            }
        }
        Expr::Select { arms, default, .. } => collect_select_uses(arms, default.as_ref(), locals, uses),
        Expr::Literal(_, _)
        | Expr::Return(None, _)
        | Expr::Break(None, _)
        | Expr::Continue(_)
        // `quote { .. }`/`#(expr)` (`phase-9-comptime` Decision 7): not
        // relevant to this function's own spawn-capture-shape analysis.
        | Expr::Quote(..)
        | Expr::Splice(..) => {}
    }
}

/// What one iteration of a loop uses the next one may use again, so it stays
/// in use up to the loop's end. A local of the body itself is unaffected: the
/// body's own block records its uses.
fn collect_loop_uses(span: Span, uses: &mut HashMap<LocalId, Span>, collect: impl FnOnce(&mut HashMap<LocalId, Span>)) {
    let mut inside = HashMap::new();
    collect(&mut inside);
    uses.extend(inside.into_keys().map(|id| (id, end_of_span(span))));
}

fn collect_block_uses(block: &Block, locals: &Locals, uses: &mut HashMap<LocalId, Span>) {
    for statement in &block.stmts {
        collect_statement_uses(statement, locals, uses);
    }
    if let Some(tail) = &block.tail {
        collect_expr_uses(tail, locals, uses);
    }
}

fn collect_select_uses(
    arms: &[SelectArm],
    default: Option<&Block>,
    locals: &Locals,
    uses: &mut HashMap<LocalId, Span>,
) {
    for arm in arms {
        collect_expr_uses(&arm.operation, locals, uses);
        collect_block_uses(&arm.body, locals, uses);
    }
    if let Some(default) = default {
        collect_block_uses(default, locals, uses);
    }
}

/// Whether a value of the resolved type `ty` is copied rather than moved;
/// `None` when the type is not known.
fn type_is_copy(ty: &paco_types::Type, copy_names: &HashSet<String>) -> Option<bool> {
    match ty {
        paco_types::Type::Unknown | paco_types::Type::Error => None,
        _ => Some(paco_types::is_copy(ty, copy_names)),
    }
}

fn typed_copy(expr: &Expr, program: &Program, state: &OwnershipState) -> Option<bool> {
    type_is_copy(program.expr_types.get(expr)?, &state.copy_names)
}

/// Whether the type checker says that `expr` copies. A binding made by a
/// pattern, as in `for i in 1..=3`, may not have a type of its own here.
fn reads_copy(expr: &Expr, program: &Program, state: &OwnershipState) -> bool {
    typed_copy(expr, program, state) == Some(true)
}

fn expr_is_copy(expr: &Expr, program: &Program, state: &OwnershipState) -> bool {
    if let Some(copy) = typed_copy(expr, program, state) {
        return copy;
    }
    match expr {
        Expr::Literal(literal, _) => !matches!(literal, Literal::String(_)),
        Expr::Ident(..) => state.get(expr).is_some_and(|binding| binding.copy),
        Expr::Call { .. } if program.calls_value(expr) => {
            expr_ty(expr, program, state).as_ref().is_some_and(|ty| ty_is_copy(ty, &state.copy_names))
        }
        Expr::Call { callee, .. } => {
            let Expr::Ident(name, _) = callee.as_ref() else {
                return false;
            };
            program
                .functions
                .get(name)
                .and_then(|signature| signature.return_ty.as_ref())
                .is_some_and(|ty| ty_is_copy(ty, &state.copy_names))
        }
        Expr::MethodCall { receiver, method, .. }
            if paco_types::float_intrinsic_arity(method).is_some()
                && method_signature(receiver, method, program, state).is_none() =>
        {
            true
        }
        Expr::MethodCall { .. } | Expr::AssociatedCall { .. } | Expr::Field { .. } => {
            expr_ty(expr, program, state).as_ref().is_some_and(|ty| ty_is_copy(ty, &state.copy_names))
        }
        Expr::Binary { .. } | Expr::Unary { .. } => true,
        _ => false,
    }
}

/// The value a method receiver or a field base holds in an `Rc` or `Arc`, when
/// it is used through one.
fn shared_value<'p>(expr: &Expr, program: &'p Program) -> Option<&'p paco_types::Type> {
    let mut ty = paco_types::see_through(program.expr_types.get(expr)?, *program.seen_through.get(expr)?);
    while let paco_types::Type::Borrow { ty: inner, .. } = ty {
        ty = inner;
    }
    Some(ty)
}

/// Whether the place `expr` is a part of a value in an `Rc` or `Arc`.
fn is_shared_place(expr: &Expr, program: &Program) -> bool {
    match expr {
        Expr::Field { base, .. } | Expr::Index { base, .. } => {
            shared_value(base, program).is_some() || is_shared_place(base, program)
        }
        _ => false,
    }
}

/// The type `expr` has as a method receiver or a field base: a shared borrow
/// of the value, when it is used through an `Rc` or `Arc`.
fn used_ty(expr: &Expr, program: &Program, state: &OwnershipState) -> Option<Ty> {
    match shared_value(expr, program) {
        Some(ty) => type_to_ty(ty, expr_span(expr)).map(|ty| borrow_ty(ty, false)),
        None => expr_ty(expr, program, state),
    }
}

/// `used_ty` as the type checker has it, without that borrow.
fn used_type<'p>(expr: &Expr, program: &'p Program) -> Option<&'p paco_types::Type> {
    shared_value(expr, program).or_else(|| program.expr_types.get(expr))
}

/// The type of a variable that starts as `value`. `Vec::new()` doesn't say what
/// the `Vec` holds and `collect` returns its own `C`, and the checked type says
/// both.
fn value_ty(value: &Expr, program: &Program, state: &OwnershipState) -> Option<Ty> {
    let ty = expr_ty(value, program, state)?;
    if !omits_arguments(&ty, program) && !names_parameter(&ty, program) {
        return Some(ty);
    }
    let checked = program.expr_types.get(value);
    Some(checked.and_then(|checked| type_to_ty(checked, expr_span(value))).unwrap_or(ty))
}

/// Whether `ty` names a generic type without its arguments.
fn omits_arguments(ty: &Ty, program: &Program) -> bool {
    matches!(ty, Ty::Path(path, _)
        if program.type_params.get(&path.join("::")).is_some_and(|params| !params.is_empty()))
}

fn expr_ty(expr: &Expr, program: &Program, state: &OwnershipState) -> Option<Ty> {
    let typed = || type_to_ty(program.expr_types.get(expr)?, expr_span(expr));
    if program.opened.contains_key(expr) {
        return typed();
    }
    match expr {
        Expr::Unary { op: UnaryOp::Deref, expr: pointer, .. } if program.is_box(pointer) => typed(),
        Expr::Binary { op, left, right, .. }
            if let Some(method) = operator_method(*op)
                && let left_ty = used_ty(left, program, state)
                && let Some(signature) = signature_on(left, left_ty.as_ref(), method, program, state) =>
        {
            signature.return_ty.clone().map(|ty| {
                let mut substitutions =
                    method_call_substitutions(signature, std::slice::from_ref(right.as_ref()), program, state);
                if let Some(receiver_ty) = left_ty {
                    let receiver_ty = match receiver_ty {
                        Ty::Borrow { ty, .. } => *ty,
                        other => other,
                    };
                    substitutions.insert("Self".to_string(), receiver_ty);
                }
                substitute_ty(ty, &substitutions)
            })
        }
        Expr::Literal(literal, span) => Some(literal_ty(literal, *span)),
        Expr::Ident(..) => state.get(expr).and_then(|binding| binding.ty.clone()),
        Expr::Block(block) | Expr::Unsafe(block, _) => block_ty(block, program, state),
        Expr::Try { .. } | Expr::Select { .. } | Expr::Loop { .. } => typed(),
        Expr::If { then_branch, else_branch, .. } => {
            let then_ty = block_ty(then_branch, program, state)?;
            let else_ty = else_branch.as_ref().and_then(|branch| expr_ty(branch, program, state))?;
            if same_ty_shape(&then_ty, &else_ty) { Some(then_ty) } else { None }
        }
        Expr::Match { arms, .. } => {
            let first_ty = arms.first().and_then(|arm| match_arm_body_ty(expr, arm, program, state))?;
            if arms
                .iter()
                .all(|arm| match_arm_body_ty(expr, arm, program, state).is_some_and(|ty| same_ty_shape(&ty, &first_ty)))
            {
                Some(first_ty)
            } else {
                None
            }
        }
        Expr::StructLiteral { ty, .. } => Some(built_ty(ty, program)),
        Expr::Tuple(items, span) if !items.is_empty() => {
            Some(Ty::Tuple(items.iter().map(|item| expr_ty(item, program, state)).collect::<Option<Vec<_>>>()?, *span))
        }
        Expr::AssociatedCall { ty, function, args, span, .. } => {
            associated_call_ty(ty, function, args, *span, program, state)
        }
        // The trait's signature says `Self::Item`, and only the checker knows
        // what the parameter's bounds make of it.
        Expr::MethodCall { receiver, .. } if is_type_param(receiver, program) => typed(),
        Expr::MethodCall { receiver, method, args, .. } => method_call_ty(receiver, method, args, program, state),
        Expr::Field { base, field, .. } => field_ty(base, field, program, state),
        Expr::Borrow { mutable, expr, span } => Some(Ty::Borrow {
            mutable: *mutable,
            lifetime: None,
            ty: Box::new(expr_ty(expr, program, state)?),
            span: *span,
        }),
        Expr::Call { callee, args, .. } if program.calls_value(expr) => {
            method_call_ty(callee, ast::CALL_METHOD, args, program, state)
        }
        Expr::Call { callee, args, .. } => {
            let Expr::Ident(name, _) = callee.as_ref() else {
                return typed();
            };
            if state.get(callee).is_some() {
                return typed();
            }
            function_call_ty(name, args, expr_span(expr), program, state)
        }
        Expr::Closure { span, .. } => type_to_ty(program.expr_types.get(expr)?, *span),
        _ => None,
    }
}

fn method_call_ty(
    receiver: &Expr,
    method: &str,
    args: &[Expr],
    program: &Program,
    state: &OwnershipState,
) -> Option<Ty> {
    // Taken once: in a chain, the receiver is every call before this one.
    let receiver_ty = used_ty(receiver, program, state);
    signature_on(receiver, receiver_ty.as_ref(), method, program, state).and_then(|signature| {
        signature.return_ty.clone().map(|ty| {
            let mut substitutions = method_call_substitutions(signature, args, program, state);
            if let Some(receiver_ty) = receiver_ty {
                let receiver_ty = match receiver_ty {
                    Ty::Borrow { ty, .. } if !program.takes_borrow_as_self(receiver, method) => *ty,
                    other => other,
                };
                // The receiver's own type arguments: `T` is `i64` in `SliceIter<i64>`'s `next`.
                for (param, arg) in type_substitutions(&receiver_ty, program) {
                    substitutions.entry(param).or_insert(arg);
                }
                substitutions.insert("Self".to_string(), receiver_ty);
            }
            substitute_ty(ty, &substitutions)
        })
    })
}

fn function_call_ty(name: &str, args: &[Expr], span: Span, program: &Program, state: &OwnershipState) -> Option<Ty> {
    if program.grads.contains(name) {
        return program.grad_result_ty(args, span);
    }
    let signature = program.functions.get(name)?;
    let return_ty = signature.return_ty.clone()?;
    Some(substitute_ty(return_ty, &call_substitutions(signature, args, program, state)))
}

fn associated_call_ty(
    ty: &Ty,
    function: &str,
    args: &[Expr],
    span: Span,
    program: &Program,
    state: &OwnershipState,
) -> Option<Ty> {
    if let Some((receiver, args)) = program.trait_path_receiver(ty, args) {
        return method_call_ty(receiver, function, args, program, state);
    }
    if let Some((name, _)) = program.module_function(ty, function) {
        return function_call_ty(&name, args, span, program, state);
    }
    program
        .associated(ty, function)
        .and_then(|signature| {
            signature.return_ty.clone().map(|return_ty| match return_ty {
                Ty::Path(path, _) if path == ["Self"] => ty.clone(),
                return_ty => {
                    let mut substitutions = call_substitutions(signature, args, program, state);
                    substitutions.insert("Self".to_string(), ty.clone());
                    substitute_ty(return_ty, &substitutions)
                }
            })
        })
        .or_else(|| Some(ty.clone()))
}

fn block_ty(block: &Block, program: &Program, state: &OwnershipState) -> Option<Ty> {
    let mut local_state = state.clone();
    local_state.push_scope(block.span);
    for statement in &block.stmts {
        if let Stmt::Let(statement) = statement {
            let binding_ty = statement
                .ty
                .clone()
                .or_else(|| statement.value.as_ref().and_then(|expr| value_ty(expr, program, &local_state)));
            let copy = binding_ty.as_ref().map_or_else(
                || statement.value.as_ref().is_some_and(|expr| expr_is_copy(expr, program, &local_state)),
                |ty| ty_is_copy(ty, &local_state.copy_names),
            );
            bind_pattern(&statement.pattern, copy, binding_ty, program, &mut local_state);
        }
    }
    block.tail.as_ref().and_then(|tail| expr_ty(tail, program, &local_state))
}

fn match_arm_body_ty(match_expr: &Expr, arm: &MatchArm, program: &Program, state: &OwnershipState) -> Option<Ty> {
    let Expr::Match { scrutinee, .. } = match_expr else {
        return None;
    };
    let (scrutinee_ty, _) = match_subject(scrutinee, program, state);
    let scrutinee_copy = scrutinee_ty.as_ref().is_some_and(|ty| ty_is_copy(ty, &state.copy_names));
    let mut arm_state = state.clone();
    arm_state.push_scope(expr_span(&arm.body));
    bind_pattern(&arm.pattern, scrutinee_copy, scrutinee_ty, program, &mut arm_state);
    expr_ty(&arm.body, program, &arm_state)
}

/// The type a `match`'s arms bind against, and whether it is `Copy`: a borrow
/// of the scrutinee's own when the match goes through one (spec §5).
fn match_subject(scrutinee: &Expr, program: &Program, state: &OwnershipState) -> (Option<Ty>, bool) {
    let ty = expr_ty(scrutinee, program, state);
    match program.borrowed_matches.get(scrutinee) {
        Some(&mutable) => (ty.map(|ty| borrow_ty(ty, mutable)), !mutable),
        None => (ty, expr_is_copy(scrutinee, program, state)),
    }
}

/// A match with an arm that looks inside a borrow only reads the borrow, so
/// it never moves the scrutinee.
fn matches_referent(scrutinee: &Expr, program: &Program) -> bool {
    program.referent_matches.contains(scrutinee)
}

fn borrow_ty(ty: Ty, mutable: bool) -> Ty {
    Ty::Borrow { mutable, lifetime: None, ty: Box::new(ty), span: Span::new_root(0, 0) }
}

fn equality_method(op: paco_syntax::ast::BinaryOp) -> Option<&'static str> {
    use paco_syntax::ast::BinaryOp;
    matches!(op, BinaryOp::Eq | BinaryOp::Ne).then_some("eq")
}

fn ordering_method(op: paco_syntax::ast::BinaryOp) -> Option<&'static str> {
    use paco_syntax::ast::BinaryOp;
    matches!(op, BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge).then_some("cmp")
}

fn operator_method(op: paco_syntax::ast::BinaryOp) -> Option<&'static str> {
    use paco_syntax::ast::BinaryOp;
    match op {
        BinaryOp::Add => Some("add"),
        BinaryOp::Sub => Some("sub"),
        BinaryOp::Mul => Some("mul"),
        BinaryOp::Div => Some("div"),
        BinaryOp::Rem => Some("rem"),
        _ => None,
    }
}

fn literal_ty(literal: &Literal, span: Span) -> Ty {
    let name = match literal {
        Literal::Int(_) => "i64",
        Literal::Float(_) => "float",
        Literal::Bool(_) => "bool",
        Literal::String(_) => "string",
        Literal::Char(_) => "char",
    };
    Ty::Path(vec![name.to_string()], span)
}

fn field_ty(base: &Expr, field: &str, program: &Program, state: &OwnershipState) -> Option<Ty> {
    let base_ty = used_ty(base, program, state)?;
    field_ty_from_type(&base_ty, field, program)
}

fn field_ty_from_type(base_ty: &Ty, field: &str, program: &Program) -> Option<Ty> {
    let name = type_name(base_ty)?;
    let ty = program.fields.get(&(name, field.to_string()))?.clone();
    Some(substitute_ty(ty, &type_substitutions(base_ty, program)))
}

/// The type a literal builds: the enum for `Shape::Rect { .. }`.
fn built_ty(ty: &Ty, program: &Program) -> Ty {
    if let Ty::Path(path, _) | Ty::Generic { path, .. } = ty
        && let Some((variant, owner)) = path.split_last()
        && program.variants.contains_key(&(owner.join("::"), variant.clone()))
    {
        return ty.with_path(owner.to_vec());
    }
    ty.clone()
}

/// Where the field `name` of the variant a pattern's `path` names is in its payload.
fn variant_field_index(path: &[String], name: &str, program: &Program) -> Option<usize> {
    let [.., owner, variant] = path else { return None };
    program.variant_names.get(&(owner.clone(), variant.clone()))?.iter().position(|field| field == name)
}

fn variant_tys_from_pattern(path: &[String], scrutinee_ty: Option<&Ty>, program: &Program) -> Vec<Ty> {
    let Some(variant_name) = path.last() else {
        return Vec::new();
    };
    // The segment before the variant names the enum, after any module path.
    let enum_name = if path.len() >= 2 { path.get(path.len() - 2).cloned() } else { scrutinee_ty.and_then(type_name) };
    let Some(enum_name) = enum_name else {
        return Vec::new();
    };
    let substitutions = scrutinee_ty.map(|ty| type_substitutions(ty, program)).unwrap_or_default();
    program
        .variants
        .get(&(enum_name, variant_name.clone()))
        .map(|fields| fields.iter().cloned().map(|field| substitute_ty(field, &substitutions)).collect())
        .unwrap_or_default()
}

fn call_substitutions(
    signature: &FunctionSignature,
    args: &[Expr],
    program: &Program,
    state: &OwnershipState,
) -> HashMap<String, Ty> {
    let mut substitutions = HashMap::new();
    for (param, arg) in signature.params.iter().zip(args) {
        collect_substitutions(param, &expr_ty(arg, program, state), &signature.generics, &mut substitutions);
    }
    for generic in &signature.generics {
        substitutions.entry(generic.clone()).or_insert_with(|| Ty::Path(vec![generic.clone()], Span::new_root(0, 0)));
    }
    substitutions
}

fn method_call_substitutions(
    signature: &FunctionSignature,
    args: &[Expr],
    program: &Program,
    state: &OwnershipState,
) -> HashMap<String, Ty> {
    let mut substitutions = HashMap::new();
    for (param, arg) in signature.params.iter().skip(1).zip(args) {
        collect_substitutions(param, &expr_ty(arg, program, state), &signature.generics, &mut substitutions);
    }
    for generic in &signature.generics {
        substitutions.entry(generic.clone()).or_insert_with(|| Ty::Path(vec![generic.clone()], Span::new_root(0, 0)));
    }
    substitutions
}

fn type_substitutions(ty: &Ty, program: &Program) -> HashMap<String, Ty> {
    let mut substitutions = HashMap::new();
    if let Ty::Generic { path, args, .. } = ty
        && let Some(name) = path.first()
        && let Some(params) = program.type_params.get(name)
    {
        for (param, arg) in params.iter().zip(args) {
            substitutions.insert(param.clone(), arg.clone());
        }
    }
    substitutions
}

fn collect_substitutions(param: &Ty, arg: &Option<Ty>, generics: &[String], substitutions: &mut HashMap<String, Ty>) {
    let Some(arg) = arg else {
        return;
    };
    match (param, arg) {
        (Ty::Path(path, _), arg) if path.len() == 1 && generics.contains(&path[0]) => {
            substitutions.entry(path[0].clone()).or_insert_with(|| arg.clone());
        }
        (
            Ty::Generic { path: param_path, args: param_args, .. },
            Ty::Generic { path: arg_path, args: arg_args, .. },
        ) if param_path == arg_path => {
            for (param_arg, arg_arg) in param_args.iter().zip(arg_args) {
                collect_substitutions(param_arg, &Some(arg_arg.clone()), generics, substitutions);
            }
        }
        (Ty::Tuple(param_items, _), Ty::Tuple(arg_items, _)) | (Ty::Array(param_items, _), Ty::Array(arg_items, _)) => {
            for (param_item, arg_item) in param_items.iter().zip(arg_items) {
                collect_substitutions(param_item, &Some(arg_item.clone()), generics, substitutions);
            }
        }
        _ => {}
    }
}

fn substitute_ty(ty: Ty, substitutions: &HashMap<String, Ty>) -> Ty {
    match ty {
        Ty::Path(path, span) if path.len() == 1 => substitutions.get(&path[0]).cloned().unwrap_or(Ty::Path(path, span)),
        Ty::Generic { path, args, span } => {
            Ty::Generic { path, args: args.into_iter().map(|arg| substitute_ty(arg, substitutions)).collect(), span }
        }
        Ty::Tuple(items, span) => {
            Ty::Tuple(items.into_iter().map(|item| substitute_ty(item, substitutions)).collect(), span)
        }
        Ty::Slice(item, span) => Ty::Slice(Box::new(substitute_ty(*item, substitutions)), span),
        Ty::Array(args, span) => {
            Ty::Array(args.into_iter().map(|arg| substitute_ty(arg, substitutions)).collect(), span)
        }
        Ty::Borrow { mutable, lifetime, ty, span } => {
            Ty::Borrow { mutable, lifetime, ty: Box::new(substitute_ty(*ty, substitutions)), span }
        }
        Ty::Fn { params, return_ty, extern_abi, is_unsafe, is_move, span } => Ty::Fn {
            params: params.into_iter().map(|param| substitute_ty(param, substitutions)).collect(),
            return_ty: return_ty.map(|ty| Box::new(substitute_ty(*ty, substitutions))),
            extern_abi,
            is_unsafe,
            is_move,
            span,
        },
        other => other,
    }
}

fn same_ty_shape(left: &Ty, right: &Ty) -> bool {
    match (left, right) {
        (Ty::Path(left, _), Ty::Path(right, _)) => left == right,
        (
            Ty::Generic { path: left_path, args: left_args, .. },
            Ty::Generic { path: right_path, args: right_args, .. },
        ) => {
            left_path == right_path
                && left_args.len() == right_args.len()
                && left_args.iter().zip(right_args).all(|(left, right)| same_ty_shape(left, right))
        }
        (Ty::Tuple(left, _), Ty::Tuple(right, _)) => {
            left.len() == right.len() && left.iter().zip(right).all(|(left, right)| same_ty_shape(left, right))
        }
        (Ty::Slice(left, _), Ty::Slice(right, _)) => same_ty_shape(left, right),
        (Ty::Array(left, _), Ty::Array(right, _)) => same_ty_shape(&left[0], &right[0]),
        (Ty::Borrow { mutable: left_mutable, ty: left, .. }, Ty::Borrow { mutable: right_mutable, ty: right, .. }) => {
            left_mutable == right_mutable && same_ty_shape(left, right)
        }
        (Ty::Dyn { trait_path: left, .. }, Ty::Dyn { trait_path: right, .. }) => left == right,
        (
            Ty::Fn { params: left_params, return_ty: left_return, is_move: left_move, .. },
            Ty::Fn { params: right_params, return_ty: right_return, is_move: right_move, .. },
        ) => {
            left_move == right_move
                && left_params.len() == right_params.len()
                && left_params.iter().zip(right_params).all(|(left, right)| same_ty_shape(left, right))
                && match (left_return, right_return) {
                    (Some(left), Some(right)) => same_ty_shape(left, right),
                    (None, None) => true,
                    _ => false,
                }
        }
        (Ty::Infer(_), Ty::Infer(_)) | (Ty::Never(_), Ty::Never(_)) => true,
        _ => false,
    }
}

fn method_signature<'a>(
    receiver: &Expr,
    method: &str,
    program: &'a Program,
    state: &OwnershipState,
) -> Option<&'a FunctionSignature> {
    signature_on(receiver, used_ty(receiver, program, state).as_ref(), method, program, state)
}

/// `method_signature` for a receiver whose type, by `used_ty`, is `receiver_ty`.
fn signature_on<'a>(
    receiver: &Expr,
    receiver_ty: Option<&Ty>,
    method: &str,
    program: &'a Program,
    state: &OwnershipState,
) -> Option<&'a FunctionSignature> {
    // `for_iter_value` has already turned an iterator's `$iter` into the iterator itself.
    let method = if method == ast::FOR_ITER_METHOD { for_iter_method(receiver, program, state) } else { method };
    if let Some(name) = program.object_trait(receiver, method) {
        return program.traits.get(paco_types::trait_name(name))?.get(method);
    }
    let site = receiver.node();
    let lookup = |name: String| program.method(&name, method, site);
    receiver_ty
        .and_then(type_name)
        .and_then(lookup)
        // A local bound from `+`, a builtin, or a generic's `T` has no syntactic type here; the checker knows it.
        .or_else(|| typed_type_name(receiver, program).and_then(lookup))
        .or_else(|| program.intrinsics.get(method))
        .or_else(|| match used_type(receiver, program)? {
            paco_types::Type::Generic(name) => bound_method(name, method, site, program, state),
            paco_types::Type::Borrow { ty, .. } => match ty.as_ref() {
                paco_types::Type::Generic(name) => bound_method(name, method, site, program, state),
                _ => None,
            },
            _ => None,
        })
}

/// `method` as the trait the type checker resolved the call at `site` to
/// declares it, or else the first bound of the type parameter `param` that
/// has it.
fn bound_method<'a>(
    param: &str,
    method: &str,
    site: Option<NodeId>,
    program: &'a Program,
    state: &OwnershipState,
) -> Option<&'a FunctionSignature> {
    let resolved = program.trait_calls.get(site).filter(|call| call.method == method);
    if let Some(found) =
        resolved.and_then(|call| program.traits.get(paco_types::trait_name(&call.trait_id))?.get(method))
    {
        return Some(found);
    }
    state.bounds.get(param)?.iter().find_map(|bound| program.traits.get(bound)?.get(method))
}

/// The method a desugared `for` calls on `iterated` (`paco_types::for_iter_method`).
fn for_iter_method(iterated: &Expr, program: &Program, state: &OwnershipState) -> &'static str {
    if let Some(ty) = program.expr_types.get(iterated) {
        return paco_types::for_iter_method(ty);
    }
    match expr_ty(iterated, program, state) {
        Some(Ty::Borrow { mutable, .. }) => {
            if mutable {
                "iter_mut"
            } else {
                "iter"
            }
        }
        _ => "into_iter",
    }
}

/// Whether the type of `expr`, or what it borrows, is a type parameter.
fn is_type_param(expr: &Expr, program: &Program) -> bool {
    let mut ty = used_type(expr, program);
    while let Some(paco_types::Type::Borrow { ty: referent, .. }) = ty {
        ty = Some(referent);
    }
    matches!(ty, Some(paco_types::Type::Generic(_)))
}

fn typed_type_name(expr: &Expr, program: &Program) -> Option<String> {
    let mut ty = used_type(expr, program)?;
    while let paco_types::Type::Borrow { ty: referent, .. } = ty {
        ty = referent;
    }
    paco_types::target_type_name(ty)
}

fn associated_function_params<'a>(ty: &Ty, function: &str, program: &'a Program) -> Option<&'a [Ty]> {
    if let Some((_, signature)) = program.module_function(ty, function) {
        return Some(&signature.params);
    }
    program.associated(ty, function).map(|signature| signature.params.as_slice())
}

fn type_name(ty: &Ty) -> Option<String> {
    match ty {
        Ty::Path(path, _) | Ty::Generic { path, .. } => Some(path.join("::")),
        Ty::Slice(..) => Some(paco_types::SLICE_TYPE_NAME.to_string()),
        Ty::Array(..) => Some(paco_types::ARRAY_TYPE_NAME.to_string()),
        Ty::Borrow { ty, .. } => type_name(ty),
        _ => None,
    }
}

fn resolve_self_ty(ty: &Ty, self_ty: Option<&str>) -> Ty {
    let Some(self_ty) = self_ty else { return ty.clone() };
    match ty {
        Ty::Path(path, span) if path.first().is_some_and(|name| name == "Self") => {
            Ty::Path(vec![self_ty.to_string()], *span)
        }
        Ty::Borrow { mutable, lifetime, ty: inner, span } => Ty::Borrow {
            mutable: *mutable,
            lifetime: lifetime.clone(),
            ty: Box::new(resolve_self_ty(inner, Some(self_ty))),
            span: *span,
        },
        other => other.clone(),
    }
}

fn ty_is_copy(ty: &Ty, copy_names: &HashSet<String>) -> bool {
    if let Ty::Borrow { mutable, .. } = ty {
        return !mutable;
    }
    ty_to_type(ty, copy_names).is_some_and(|ty| paco_types::is_copy(&ty, copy_names))
}

/// The resolved type a syntax `Ty` names, for the shared `Copy` predicate.
/// Names in `copy_names` are a derived-`Copy` type or a `Copy`-bounded type
/// parameter; a path with no arguments to one is `Generic`, a generic
/// application is a struct so its arguments are still checked.
fn ty_to_type(ty: &Ty, copy_names: &HashSet<String>) -> Option<paco_types::Type> {
    use paco_types::Type as Resolved;
    Some(match ty {
        Ty::Path(path, _) => type_from_path(path, &[], copy_names, false),
        Ty::Generic { path, args, .. } => {
            let args = args.iter().map(|arg| ty_to_type(arg, copy_names)).collect::<Option<Vec<_>>>()?;
            type_from_path(path, &args, copy_names, true)
        }
        Ty::Tuple(items, _) => {
            Resolved::Tuple(items.iter().map(|item| ty_to_type(item, copy_names)).collect::<Option<Vec<_>>>()?)
        }
        Ty::Slice(inner, _) => Resolved::Slice(Box::new(ty_to_type(inner, copy_names)?)),
        // Only whether it copies matters, and the length has no say in it.
        Ty::Array(args, _) => Resolved::array(ty_to_type(&args[0], copy_names)?, Resolved::Unknown),
        Ty::Borrow { mutable, ty, .. } => {
            Resolved::Borrow { mutable: *mutable, ty: Box::new(ty_to_type(ty, copy_names)?) }
        }
        Ty::RawPointer { mutable, ty, .. } => {
            Resolved::RawPointer { mutable: *mutable, ty: Box::new(ty_to_type(ty, copy_names)?) }
        }
        Ty::Dyn { trait_path, .. } => Resolved::Dyn(trait_path.join("::")),
        Ty::Fn { params, return_ty, extern_abi, is_unsafe, is_move, .. } => Resolved::Fn(
            params.iter().map(|param| ty_to_type(param, copy_names)).collect::<Option<Vec<_>>>()?,
            Box::new(return_ty.as_ref().map_or(Some(Resolved::Unit), |ty| ty_to_type(ty, copy_names))?),
            extern_abi.clone(),
            *is_unsafe,
            *is_move,
        ),
        Ty::Never(_) => Resolved::Never,
        Ty::Infer(_)
        | Ty::Const(_, _)
        | Ty::DynDim(_)
        | Ty::Expand(_, _)
        | Ty::AssocBinding(..)
        | Ty::Existential(_, _)
        | Ty::Splice(_, _) => {
            return None;
        }
    })
}

fn type_from_path(
    path: &[String],
    args: &[paco_types::Type],
    copy_names: &HashSet<String>,
    generic: bool,
) -> paco_types::Type {
    use paco_types::{FloatWidth, IntWidth, Type as Resolved};
    let name = path.join("::");
    match path {
        [name] if name == "i8" => Resolved::Int(IntWidth::I8),
        [name] if name == "i16" => Resolved::Int(IntWidth::I16),
        [name] if name == "i32" => Resolved::Int(IntWidth::I32),
        [name] if name == "i64" => Resolved::Int(IntWidth::I64),
        [name] if name == "u8" => Resolved::Int(IntWidth::U8),
        [name] if name == "u16" => Resolved::Int(IntWidth::U16),
        [name] if name == "u32" => Resolved::Int(IntWidth::U32),
        [name] if name == "u64" => Resolved::Int(IntWidth::U64),
        [name] if name == "bool" => Resolved::Bool,
        [name] if name == "char" => Resolved::Char,
        [name] if name == "string" => Resolved::String,
        [name] if name == "type" => Resolved::TypeValue(Box::new(Resolved::Unknown)),
        [name] if name == "Code" => Resolved::Code,
        [name] => match FloatWidth::from_name(name) {
            Some(width) => Resolved::Float(width),
            None if !generic && copy_names.contains(name) => Resolved::Generic(name.clone()),
            None => Resolved::Struct(name.clone(), args.to_vec()),
        },
        _ => Resolved::Struct(name, args.to_vec()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn primitive_copy_classification_matches_ownership_rules() {
        for name in [
            "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f16", "bf16", "f32", "f64", "f8e4m3", "f8e5m2",
            "float", "bool", "char",
        ] {
            assert!(ty_is_copy(&path_ty(name), &HashSet::new()), "{name} should be Copy");
        }
        assert!(!ty_is_copy(&path_ty("int"), &HashSet::new()), "int is no longer a valid type");
        assert!(!ty_is_copy(&path_ty("string"), &HashSet::new()));
    }

    #[test]
    fn only_shared_borrows_copy_for_move_analysis() {
        let borrowed =
            Ty::Borrow { mutable: false, lifetime: None, ty: Box::new(path_ty("Box")), span: Span::new_root(0, 0) };

        assert!(ty_is_copy(&borrowed, &HashSet::new()));
        let unique =
            Ty::Borrow { mutable: true, lifetime: None, ty: Box::new(path_ty("Box")), span: Span::new_root(0, 0) };
        assert!(!ty_is_copy(&unique, &HashSet::new()));
    }

    fn path_ty(name: &str) -> Ty {
        Ty::Path(vec![name.to_string()], Span::new_root(0, 0))
    }
}
