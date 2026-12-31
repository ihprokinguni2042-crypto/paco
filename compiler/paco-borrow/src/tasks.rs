//! What crosses from one task into another (spec §3, "What may cross into a
//! task"): the checks inside one function, and the ones a type parameter
//! postpones to the call that instantiates it.

use std::collections::{BTreeMap, BTreeSet};

use paco_span::Definition;
use paco_syntax::ast::{base_method_name, split_method_symbol};
use paco_types::{Callee, GenericCall, TaskTypes, Type, TypedModule, UnsafeKind, UnsafePath};

use super::*;

/// What a type parameter has to be, because of where its values go.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Need {
    TaskSafe(String),
    /// Holds no borrow.
    Owned(String),
    /// Holds no borrow and no `fn` value, because a cell holds it.
    CellContent(String),
    /// Hidden behind a trait object that says it holds no borrow.
    HiddenOwned(String),
    /// Hidden behind a trait object that says it is task-safe.
    HiddenTaskSafe(String),
    /// Its method of this name is called, so what that method needs applies.
    Method(String, String),
}

/// A module's part in [`check_task_needs`].
#[derive(Clone, Debug, Default)]
pub struct TaskSummary {
    pub(super) types: TaskTypes,
    calls: Vec<GenericCall>,
    /// Each function and `Type::method` declared here, with a method's `Self`.
    items: HashMap<String, Option<Type>>,
    needs: Needs,
    /// See [`TaskLinks::functions`].
    linked: HashSet<Definition>,
}

/// What [`check_task_needs`] found to go from one function to another.
#[derive(Debug, Default)]
pub struct TaskLinks {
    items: BTreeSet<(usize, String)>,
    functions: HashSet<Definition>,
}

impl TaskLinks {
    /// The items, by module, whose type parameters have to be something.
    pub fn items(&self) -> &BTreeSet<(usize, String)> {
        &self.items
    }

    /// The functions that a check of only some of the program can't leave
    /// out, because what they say reaches another: those that need something
    /// of their type parameters, that call one of [`TaskLinks::items`], or
    /// that count towards an instantiation limit.
    pub fn functions(&self) -> &HashSet<Definition> {
        &self.functions
    }
}

/// Per item, what its type parameters have to be, with the place a value
/// crosses and the type parameter's name there.
type Needs = HashMap<String, BTreeMap<Need, (Span, String)>>;

/// One module of a program, as [`check_task_needs`] reads it.
pub struct TaskModule<'a> {
    pub module: &'a Module,
    pub imports: Vec<(String, &'a Module)>,
    pub tasks: &'a TaskSummary,
}

impl TaskSummary {
    pub(super) fn new(module: &Module, typed: &TypedModule<'_>) -> Self {
        let mut items = HashMap::new();
        for item in &module.items {
            let methods = match item {
                Item::Fn(function) => std::slice::from_ref(function),
                Item::Struct(decl) => &decl.methods,
                Item::Enum(decl) => &decl.methods,
                Item::Methods(block) => &block.methods,
                _ => continue,
            };
            for method in methods {
                items.insert(item_key(method, typed), typed.self_type_of(method).cloned());
            }
        }
        Self {
            types: typed.task_types().clone(),
            calls: typed.generic_calls().to_vec(),
            items,
            needs: HashMap::new(),
            linked: typed.instantiating().clone(),
        }
    }

    fn require(&mut self, item: &str, need: fn(String) -> Need, params: HashSet<String>, span: Span) {
        for param in params {
            self.linked.insert(span.anchor());
            let needs = self.needs.entry(item.to_string()).or_default();
            needs.entry(need(param.clone())).or_insert((span, param));
        }
    }
}

/// The name a call records `function` under.
pub(super) fn item_key(function: &FnDecl, typed: &TypedModule<'_>) -> String {
    match typed.self_type_of(function).and_then(paco_types::target_type_name) {
        Some(owner) => format!("{owner}::{}", function.name),
        // A trait's default method, on whatever type inherits it.
        None if function.name.starts_with('<') => format!("Self::{}", function.name),
        None => function.name.clone(),
    }
}

/// `PACO-E0602` for a `ty` hidden behind a trait object that owns it: `object`,
/// when the place that makes it is known.
fn holds_borrow_as_object(ty: &Type, object: Option<&str>, span: Span) -> Diagnostic {
    let object = object.map_or("an owned trait object".to_string(), |object| format!("`{object}`"));
    let verb = if matches!(ty, Type::Borrow { .. }) { "it is" } else { "it holds" };
    let message = format!("`{}` cannot be hidden behind {object}: {verb} a borrow", ty.name());
    Diagnostic::error("PACO-E0602", span, message)
        .with_note("store an owned value or an `Arc`, or use `&dyn`, which may hide a borrow")
}

/// `PACO-E0505` for a `ty` hidden behind a trait object any task may use.
fn unsafe_as_object(ty: &Type, object: Option<&str>, path: &UnsafePath, span: Span) -> Diagnostic {
    let object = object.map_or("`Box<dyn Trait>` or `Arc<dyn Trait>`".to_string(), |object| format!("`{object}`"));
    cannot_cross(&ty.name(), path, span).with_note(format!(
        "{object} may cross into any task, so what it hides has to; share through `Arc` and `Mutex`"
    ))
}

/// Checks each value `function` hides behind a trait object that owns it: the
/// object's type says that the value holds no borrow and, except for an `Rc`,
/// that it is task-safe (spec §6).
pub(super) fn check_object_coercions(
    function: &FnDecl,
    typed: &TypedModule<'_>,
    program: &Program,
    reporter: &mut Reporter,
) {
    struct Coercions<'a> {
        typed: &'a TypedModule<'a>,
        program: &'a Program,
        reporter: &'a mut Reporter,
    }
    impl Visit for Coercions<'_> {
        fn visit_expr(&mut self, expr: &Expr) {
            walk_expr(self, expr);
            let Some(coercion) = self.typed.coercion(expr) else { return };
            let (Some((owner, _)), Some(Type::Struct(_, args))) =
                (paco_types::dyn_owner(&coercion.target), self.program.expr_types.get(expr))
            else {
                return;
            };
            let Some(ty) = args.first() else { return };
            let (object, span) = (coercion.target.name(), expr_span(expr));
            let mut tasks = self.program.tasks.borrow_mut();
            let item = self.program.item.borrow();
            let mut params = HashSet::new();
            if tasks.types.holds_borrow(ty, &mut params) || tasks.types.holds_borrow_or_fn(ty) {
                self.reporter.push(holds_borrow_as_object(ty, Some(&object), span));
                return;
            }
            tasks.require(&item, Need::HiddenOwned, params, span);
            if owner == "Rc" {
                return;
            }
            let mut params = HashSet::new();
            match tasks.types.is_task_safe(ty, &mut params) {
                Ok(()) => tasks.require(&item, Need::HiddenTaskSafe, params, span),
                Err(path) => self.reporter.push(unsafe_as_object(ty, Some(&object), &path, span)),
            }
        }
    }
    Coercions { typed, program, reporter }.visit_block(&function.body);
}

fn cannot_cross(name: &str, path: &UnsafePath, span: Span) -> Diagnostic {
    let (reason, note) = match path.kind {
        UnsafeKind::SharedCell => ("it holds an `Rc`, `Cell` or `RefCell`; use `Arc` and `Mutex`", None),
        UnsafeKind::Function => (
            "it holds a `fn` value, which may borrow what it captured",
            Some("write `move` on the closure and `move fn(..)` as its type, so that it owns what it captures"),
        ),
        UnsafeKind::Dyn => ("it holds a `dyn Trait` borrow, which hides the type behind it", None),
        UnsafeKind::Generator => (
            "it holds a generator, which runs in the task that made it",
            Some("send the items through a channel, or create the generator in the task"),
        ),
        UnsafeKind::RawPointer => (
            "it holds a raw pointer",
            Some("wrap the pointer in a struct marked `#[task_safe]` if any thread may use what it points to"),
        ),
    };
    let mut diagnostic =
        Diagnostic::error("PACO-E0505", span, format!("`{name}` cannot cross into another task: {reason}"));
    if let Some((member, span)) = &path.member {
        diagnostic = diagnostic.with_secondary(*span, format!("`{member}` keeps the type in one task"));
    }
    match note {
        Some(note) => diagnostic.with_note(note),
        None => diagnostic,
    }
}

/// Checks that a value of type `ty` may cross into another task, or records
/// what that asks of the function's type parameters.
fn check_type_crossing(
    ty: &Type,
    name: &str,
    span: Span,
    why: Option<(Span, String)>,
    program: &Program,
    reporter: &mut Reporter,
) {
    let mut params = HashSet::new();
    let mut tasks = program.tasks.borrow_mut();
    match tasks.types.is_task_safe(ty, &mut params) {
        Ok(()) => tasks.require(&program.item.borrow(), Need::TaskSafe, params, span),
        Err(path) => {
            let mut diagnostic = cannot_cross(name, &path, span);
            if let Some((span, message)) = why.filter(|_| path.member.is_none()) {
                diagnostic = diagnostic.with_secondary(span, message);
            }
            reporter.push(diagnostic);
        }
    }
}

/// Records that the type parameters in `ty` may not be bound to a borrow.
fn require_owned(ty: &Type, span: Span, program: &Program) {
    let mut params = HashSet::new();
    let mut tasks = program.tasks.borrow_mut();
    tasks.types.holds_borrow(ty, &mut params);
    tasks.require(&program.item.borrow(), Need::Owned, params, span);
}

/// Checks what a new `cell` holds: `set` and `update` change it through a
/// `&self`, so a borrow put into it would be a store nothing here sees.
pub(super) fn check_cell_content(cell: &str, value: &Expr, program: &Program, reporter: &mut Reporter) {
    let Some(ty) = program.expr_types.get(value) else { return };
    if program.tasks.borrow().types.holds_borrow_or_fn(ty) {
        reporter.push(paco_types::cell_holds_borrow(cell, ty, expr_span(value)));
        return;
    }
    let mut params = HashSet::new();
    let mut tasks = program.tasks.borrow_mut();
    tasks.types.holds_borrow(ty, &mut params);
    tasks.require(&program.item.borrow(), Need::CellContent, params, expr_span(value));
}

/// A value the spawner computes and hands to a task: a borrow in the value
/// is reported where it is written, and a borrowed local the expression
/// reads is reported at the `spawn`.
pub(super) fn check_value_crossing(
    expr: &Expr,
    span: Span,
    program: &Program,
    state: &OwnershipState,
    reporter: &mut Reporter,
) {
    if let Expr::Closure { body, is_move, .. } = expr {
        program.crossed.borrow_mut().insert(expr);
        if !is_move {
            let path = UnsafePath { kind: UnsafeKind::Function, member: None };
            reporter.push(cannot_cross(&paco_syntax::fmt::format_expr(expr), &path, expr_span(expr)));
            return;
        }
        check_captures_crossing(body, span, program, state, reporter);
        return;
    }
    let name = paco_syntax::fmt::format_expr(expr);
    if let Some(direct) = bare_reference(expr, program, state) {
        report_bare_reference(&name, direct, expr_span(expr), reporter);
        return;
    }
    check_borrowed_captures(expr, span, program, state, reporter);
    if let Some(ty) = program.expr_types.get(expr) {
        require_owned(ty, expr_span(expr), program);
        let why = (span, "crosses into this task".to_string());
        check_type_crossing(ty, &name, expr_span(expr), Some(why), program, reporter);
    }
}

/// A local that a task's code names.
struct Capture {
    /// As [`bare_reference`] says.
    borrow: Option<bool>,
    /// `&self` or `&mut self`, whose uses have the type `Self`.
    borrowed_self: bool,
    ty: Option<Type>,
    used_at: Span,
}

struct Captures<'p> {
    program: &'p Program,
    state: &'p OwnershipState,
    found: BTreeMap<String, Capture>,
}

impl Visit for Captures<'_> {
    fn visit_expr(&mut self, expr: &Expr) {
        if let Some(binding) = self.state.get(expr) {
            let borrow = bare_reference(expr, self.program, self.state);
            let ty = self.program.expr_types.get(expr).cloned();
            let borrowed_self = binding.name == "self" && matches!(binding.ty, Some(Ty::Borrow { .. }));
            let capture = Capture { borrow, borrowed_self, ty, used_at: expr_span(expr) };
            self.found.entry(binding.name.clone()).or_insert(capture);
        }
        walk_expr(self, expr);
    }
}

fn captures(expr: &Expr, program: &Program, state: &OwnershipState) -> BTreeMap<String, Capture> {
    let mut captures = Captures { program, state, found: BTreeMap::new() };
    captures.visit_expr(expr);
    captures.found
}

/// Reports each borrowed local `expr` reads: a borrow's owner may be gone by
/// the time the task runs. `Arc<T>`, an owned value, is the way to share.
fn check_borrowed_captures(
    expr: &Expr,
    span: Span,
    program: &Program,
    state: &OwnershipState,
    reporter: &mut Reporter,
) {
    for (name, capture) in captures(expr, program, state) {
        if let Some(direct) = capture.borrow {
            report_bare_reference(&name, direct, span, reporter);
        }
    }
}

/// Checks every local captured by `expr`, code that runs in another task.
pub(super) fn check_captures_crossing(
    expr: &Expr,
    span: Span,
    program: &Program,
    state: &OwnershipState,
    reporter: &mut Reporter,
) {
    for (name, capture) in captures(expr, program, state) {
        if let Some(direct) = capture.borrow.or(capture.borrowed_self.then_some(true)) {
            report_bare_reference(&name, direct, span, reporter);
        } else if let Some(ty) = capture.ty {
            require_owned(&ty, capture.used_at, program);
            let why = (capture.used_at, format!("the task captures `{name}` here"));
            check_type_crossing(&ty, &name, span, Some(why), program, reporter);
        }
    }
}

/// Checks what the closure of a `Scope::spawn` captures, which may borrow: that
/// two tasks may use each value at once, and that its result may cross back.
pub(super) fn check_scoped_captures(
    body: &Expr,
    span: Span,
    program: &Program,
    state: &OwnershipState,
    reporter: &mut Reporter,
) {
    for (name, capture) in captures(body, program, state) {
        if let Some(ty) = capture.ty {
            let why = (capture.used_at, format!("the task captures `{name}` here"));
            check_type_crossing(&ty, &name, span, Some(why), program, reporter);
        }
    }
    if let Some(ty) = program.expr_types.get(body) {
        let name = ty.name();
        let why = (span, format!("the task returns `{name}`"));
        check_type_crossing(ty, &name, span, Some(why), program, reporter);
    }
}

/// Checks what a `move` closure captures: it owns all of it, and any task may
/// run it.
pub(super) fn check_move_captures(
    closure: &Expr,
    body: &Expr,
    span: Span,
    program: &Program,
    state: &OwnershipState,
    reporter: &mut Reporter,
) {
    if program.crossed.borrow().contains(closure) {
        return;
    }
    for (name, capture) in captures(body, program, state) {
        let direct = capture.borrow.or(capture.borrowed_self.then_some(true));
        // A generator also holds what it was given, and `check_type_crossing`
        // says that it stays in its task.
        let holds_fn = capture.ty.as_ref().is_some_and(|ty| {
            let types = &program.tasks.borrow().types;
            let path = types.is_task_safe(ty, &mut HashSet::new()).err();
            types.holds_borrow_or_fn(ty) && path.is_none_or(|path| path.kind != UnsafeKind::Generator)
        });
        if direct.is_some() || holds_fn {
            let (reason, note) = match direct {
                Some(true) => ("it is a borrow", "capture an owned value, such as a `clone()` or an `Arc`"),
                Some(false) => ("it holds a borrow", "capture an owned value, such as a `clone()` or an `Arc`"),
                None => ("it may be a closure that borrows", "declare its type `move fn(..)`"),
            };
            reporter.push(
                Diagnostic::error("PACO-E0602", span, format!("a `move` closure cannot capture `{name}`: {reason}"))
                    .with_secondary(capture.used_at, format!("the closure captures `{name}` here"))
                    .with_note(note),
            );
        } else if let Some(ty) = capture.ty {
            require_owned(&ty, capture.used_at, program);
            let why = (capture.used_at, format!("the `move` closure captures `{name}` here, and any task may run it"));
            check_type_crossing(&ty, &name, span, Some(why), program, reporter);
        }
    }
}

/// Checks the value `join` hands back from the task that runs `work`.
pub(super) fn check_result_crossing(work: &Expr, span: Span, program: &Program, reporter: &mut Reporter) {
    let result = match (work, program.expr_types.get(work)) {
        (Expr::Closure { body, .. }, _) => program.expr_types.get(body.as_ref()),
        (_, Some(Type::Fn(_, result, ..))) if !matches!(work, Expr::Call { .. } | Expr::MethodCall { .. }) => {
            Some(result.as_ref())
        }
        (_, ty) => ty,
    };
    if let Some(ty) = result {
        let name = ty.name();
        let why = (expr_span(work), format!("the task returns `{name}`"));
        check_type_crossing(ty, &name, span, Some(why), program, reporter);
    }
}

/// Checks the element type of `channel<T>(..)`: all that is sent crosses.
pub(super) fn check_channel_crossing(call: &Expr, program: &Program, reporter: &mut Reporter) {
    let Expr::Call { callee, type_args, .. } = call else { return };
    if !matches!(callee.as_ref(), Expr::Ident(name, _) if name == "channel") {
        return;
    }
    if let Some(Type::Tuple(ends)) = program.expr_types.get(call)
        && let Some(Type::Struct(sender, element)) = ends.first()
        && sender == "Sender"
        && let [element] = element.as_slice()
    {
        let name = element.name();
        let span = expr_span(call);
        let written = type_args.first().map_or(span, paco_syntax::parse::ty_span);
        let why = (written, format!("the channel carries `{name}`"));
        check_type_crossing(element, &name, span, Some(why), program, reporter);
    }
}

/// Checks a value given to `Sender::send`.
pub(super) fn check_sent_value(value: &Expr, program: &Program, state: &OwnershipState, reporter: &mut Reporter) {
    if let Some(direct) = bare_reference(value, program, state) {
        report_bare_reference(&paco_syntax::fmt::format_expr(value), direct, expr_span(value), reporter);
    } else if let Some(ty) = program.expr_types.get(value) {
        require_owned(ty, expr_span(value), program);
    }
}

pub(super) fn report_bare_reference(name: &str, direct: bool, span: Span, reporter: &mut Reporter) {
    let verb = if direct { "it is" } else { "it holds" };
    reporter.push(Diagnostic::error(
        "PACO-E0505",
        span,
        format!("`{name}` cannot cross into another task: {verb} a bare reference; share it through `Arc`"),
    ));
}

/// Checks what each function asked of its type parameters against every call
/// that instantiates them, across all the modules of a program.
pub fn check_task_needs(modules: &[TaskModule<'_>], reporter: &mut Reporter) -> TaskLinks {
    let linked = modules.iter().flat_map(|module| &module.tasks.linked).copied().collect();
    if modules.iter().all(|module| module.tasks.needs.is_empty()) {
        return TaskLinks { items: BTreeSet::new(), functions: linked };
    }
    let mut solver = Solver {
        modules,
        needs: modules.iter().map(|module| module.tasks.needs.clone()).collect(),
        found: BTreeMap::new(),
        linked,
        changed: true,
    };
    while std::mem::take(&mut solver.changed) {
        for (index, module) in modules.iter().enumerate() {
            for call in &module.tasks.calls {
                match &call.callee {
                    Callee::Item(name) => solver.call(index, call, name, &call.substitutions),
                    Callee::Methods { on, names } => names.iter().for_each(|name| solver.method(index, call, on, name)),
                }
            }
        }
    }
    for diagnostic in solver.found.into_values() {
        reporter.push(diagnostic);
    }
    let items = solver.needs.iter().enumerate();
    let items = items.flat_map(|(module, needs)| needs.keys().map(move |item| (module, item.clone()))).collect();
    TaskLinks { items, functions: solver.linked }
}

struct Solver<'a> {
    modules: &'a [TaskModule<'a>],
    needs: Vec<Needs>,
    /// One diagnostic per call and message.
    found: BTreeMap<(Definition, usize, String), Diagnostic>,
    linked: HashSet<Definition>,
    changed: bool,
}

impl Solver<'_> {
    fn add(&mut self, module: usize, item: &str, need: Need, origin: (Span, String)) {
        let needs = self.needs[module].entry(item.to_string()).or_default();
        if let std::collections::btree_map::Entry::Vacant(entry) = needs.entry(need) {
            entry.insert(origin);
            self.changed = true;
        }
    }

    /// The module that declares the item `name` means in `module`, and the
    /// name it has there.
    fn resolve(&self, module: usize, name: &str) -> Option<(usize, String)> {
        let name = name.strip_prefix("self::").unwrap_or(name);
        let declares = |index: usize, name: &str| {
            self.modules[index].tasks.items.contains_key(name).then(|| (index, name.to_string()))
        };
        let index_of = |target: &Module| self.modules.iter().position(|module| std::ptr::eq(module.module, target));
        let imports =
            || self.modules[module].imports.iter().filter_map(|(name, target)| Some((name, index_of(target)?)));
        let qualified = || {
            imports().find_map(|(qualifier, index)| match qualifier.as_str() {
                "" => declares(index, name),
                qualifier => declares(index, name.strip_prefix(qualifier)?.strip_prefix("::")?),
            })
        };
        // A type an import's signature brought along keeps its bare name.
        let bare = || imports().find_map(|(_, index)| declares(index, name));
        // `methods` on a type of a third module.
        let extended = || {
            let (_, name) = name.split_once("::")?;
            imports().find_map(|(_, index)| declares(index, name))
        };
        declares(module, name).or_else(qualified).or_else(bare).or_else(extended)
    }

    fn call(&mut self, module: usize, call: &GenericCall, callee: &str, substitutions: &[(String, Type)]) {
        if let Some((home, item)) = self.resolve(module, callee) {
            self.call_item(module, call, home, &item, substitutions);
        }
    }

    fn call_item(
        &mut self,
        module: usize,
        call: &GenericCall,
        home: usize,
        item: &str,
        substitutions: &[(String, Type)],
    ) {
        let Some(needs) = self.needs[home].get(item).cloned() else { return };
        self.linked.insert(call.span.anchor());
        for (need, origin) in needs {
            let (Need::TaskSafe(param)
            | Need::Owned(param)
            | Need::CellContent(param)
            | Need::HiddenOwned(param)
            | Need::HiddenTaskSafe(param)
            | Need::Method(param, _)) = &need;
            let Some((_, ty)) = substitutions.iter().find(|(name, _)| name == param) else { continue };
            let types = &self.modules[module].tasks.types;
            let mut params = HashSet::new();
            let violation = match &need {
                Need::Method(_, name) => {
                    self.method(module, call, ty, name);
                    continue;
                }
                Need::TaskSafe(_) => {
                    types.is_task_safe(ty, &mut params).err().map(|path| cannot_cross(&ty.name(), &path, call.span))
                }
                Need::Owned(_) => types.holds_borrow(ty, &mut params).then(|| {
                    let verb = if matches!(ty, Type::Borrow { .. }) { "it is" } else { "it holds" };
                    let message = format!(
                        "`{}` cannot cross into another task: {verb} a bare reference; share it through `Arc`",
                        ty.name()
                    );
                    Diagnostic::error("PACO-E0505", call.span, message)
                }),
                Need::CellContent(_) => {
                    (types.holds_borrow(ty, &mut params) || types.holds_borrow_or_fn(ty)).then(|| {
                        let message = format!(
                            "`{}` is stored in a cell: a borrow put into it could outlive its owner",
                            ty.name()
                        );
                        Diagnostic::error("PACO-E0602", call.span, message)
                    })
                }
                Need::HiddenOwned(_) => (types.holds_borrow(ty, &mut params) || types.holds_borrow_or_fn(ty))
                    .then(|| holds_borrow_as_object(ty, None, call.span)),
                Need::HiddenTaskSafe(_) => {
                    types.is_task_safe(ty, &mut params).err().map(|path| unsafe_as_object(ty, None, &path, call.span))
                }
            };
            if let Some(diagnostic) = violation {
                let key = (call.span.anchor(), call.span.start(), diagnostic.primary().message.clone());
                let label = match need {
                    Need::HiddenOwned(_) | Need::HiddenTaskSafe(_) => "is hidden behind a trait object here",
                    Need::CellContent(_) => "goes into a cell here",
                    _ => "crosses into a task here",
                };
                self.found.entry(key).or_insert(diagnostic.with_secondary(origin.0, format!("`{}` {label}", origin.1)));
                continue;
            }
            for param in params {
                let need = match need {
                    Need::Owned(_) => Need::Owned(param),
                    Need::CellContent(_) => Need::CellContent(param),
                    Need::HiddenOwned(_) => Need::HiddenOwned(param),
                    Need::HiddenTaskSafe(_) => Need::HiddenTaskSafe(param),
                    _ => Need::TaskSafe(param),
                };
                self.add(module, &call.caller, need, origin.clone());
            }
        }
    }

    /// A call of `on`'s method `name` where `on` stood for a type parameter or
    /// was hidden behind a `dyn Trait`.
    fn method(&mut self, module: usize, call: &GenericCall, on: &Type, name: &str) {
        let on = match on {
            Type::Borrow { ty, .. } => ty,
            on => on,
        };
        if let Type::Generic(param) = on {
            self.linked.insert(call.span.anchor());
            self.add(module, &call.caller, Need::Method(param.clone(), name.to_string()), (call.span, param.clone()));
            return;
        }
        let Some(owner) = paco_types::target_type_name(on) else { return };
        let plain = self.resolve(module, &format!("{owner}::{name}"));
        for (home, item) in plain.into_iter().chain(self.block_methods(&owner, name)) {
            self.method_item(module, call, on, home, &item);
        }
    }

    /// The methods `name` that `methods Owner: Trait` blocks define, in any
    /// module: a block may be in the trait's.
    fn block_methods(&self, owner: &str, name: &str) -> Vec<(usize, String)> {
        let last = |path: &str| path.rsplit("::").next().map(str::to_string);
        let defines = |item: &str| {
            split_method_symbol(item).is_some_and(|(ty, method)| {
                method.starts_with('<') && base_method_name(method) == name && (ty == "Self" || last(ty) == last(owner))
            })
        };
        let modules = self.modules.iter().enumerate();
        modules
            .flat_map(|(home, module)| module.tasks.items.keys().map(move |item| (home, item)))
            .filter(|(_, item)| defines(item))
            .map(|(home, item)| (home, item.clone()))
            .collect()
    }

    fn method_item(&mut self, module: usize, call: &GenericCall, on: &Type, home: usize, item: &str) {
        if item.starts_with("Self::") {
            self.call_item(module, call, home, item, &[("Self".to_string(), on.clone())]);
            return;
        }
        let Some(Some(template)) = self.modules[home].tasks.items.get(item) else { return };
        let (Type::Struct(_, params) | Type::Enum(_, params)) = template else { return };
        let (Type::Struct(_, args) | Type::Enum(_, args)) = on else { return };
        let bound = params.iter().zip(args).filter_map(|(param, arg)| match param {
            Type::Generic(param) => Some((param.clone(), arg.clone())),
            _ => None,
        });
        let bound: Vec<_> = bound.collect();
        self.call_item(module, call, home, item, &bound);
    }
}
