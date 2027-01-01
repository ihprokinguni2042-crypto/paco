//! Minimal name resolution for the core executable subset.

use std::collections::{HashMap, HashSet};

use paco_span::Span;

use paco_diag::{Diagnostic, Reporter};
use paco_syntax::ast::{
    Block, ConstDecl, Expr, FnDecl, GenericParam, Item, LetStmt, Module, OFFSET_OF, Pat, QuoteBody, SelectOperation,
    Stmt, Visit, walk_expr,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ResolveError;

/// Whether every module sees `name` without a declaration of it anywhere.
pub fn is_built_in(name: &str) -> bool {
    PRELUDE_VALUES.contains(&name)
}

const PRELUDE_VALUES: &[&str] = &[
    "print",
    "panic",
    "todo",
    "Some",
    "None",
    "Ok",
    "Err",
    "channel",
    "spawn_blocking",
    "slice_of_zeros",
    "array_of_zeros",
    "size_of",
    "align_of",
    "offset_of",
    "slice_sort_native",
    "slice_take",
    "value_replace",
    "slice_as_ptr",
    "slice_as_mut_ptr",
    "ptr_null",
    "ptr_null_mut",
    // `phase-9-comptime` builtins: `splice_field` is never written by a
    // user directly — the parser desugars `base.#(name)` to
    // `splice_field(base, name)` (Decision 7) — the others are ordinary
    // comptime-only builtins (Decisions 5-6).
    "splice_field",
    "fields_of",
    "variants_of",
    "is_enum",
    "type_name",
    "code_to_string",
    // `phase-9-comptime` task 7.1: `derive_display`'s own generated
    // method body (re-entry-checked as part of the *user's* module, task
    // 5.5) calls these ordinary runtime builtins by bare name — like
    // `string_concat` itself, none of them are declared as an `Item::Fn`
    // anywhere in `.paco` source, so without this they'd report a
    // spurious "name not found" the moment any generated (or hand-
    // written) code called them.
    "string_concat",
    "string_join",
    "string_join_borrowed",
    "int_to_string",
    "uint_to_string",
    "bool_to_string",
    "float_to_string",
    "float_to_fixed",
    "char_to_string",
    "string_len_bytes",
    "string_char_at",
    "string_next_char_boundary",
    "string_byte_at",
    "string_slice_utf8",
    "string_as_bytes",
    "string_to_bytes",
    "string_from_bytes",
    "bytes_write_string",
    "string_hash",
    "rt_hash_seed",
    "string_parse_float",
    "fs_read_to_string",
    "fs_write_string",
    "stdin_read_to_string",
    "stdin_read_line",
    "stderr_write",
    "stdout_write_string",
    "stdout_write_bytes",
    "stdout_flush",
    "stderr_write_string",
    "arg_count",
    "arg_at",
    "rt_sleep_ns",
    "rt_monotonic_ns",
    "rt_wall_ns",
    "rt_scope_open",
    "rt_scope_select",
    "rt_scope_limit",
    "rt_scope_deadline",
    "rt_scope_cancel",
    "rt_scope_wait",
    "rt_scope_close",
    "rt_cancelled",
    "rt_next_stack",
    "rt_wait_fd",
    "rt_exit",
    "rt_tcp_listen",
    "rt_tcp_port",
    "rt_tcp_stop_listening",
    "rt_tcp_connect",
    "rt_tcp_accept",
    "rt_tcp_read",
    "rt_tcp_read_string",
    "rt_tcp_write",
    "rt_tcp_set_deadline",
    "rt_tcp_close",
    "rt_tls_start",
    "rt_fs_read",
    "rt_fs_write",
    "rt_fs_list",
    "rt_fs_create_dir",
    "rt_fs_create_new_dir",
    "rt_fs_remove_file",
    "rt_fs_remove_dir_all",
    "rt_fs_rename",
    "rt_fs_metadata",
    "rt_fs_canonical",
    "rt_fs_set_executable",
    "rt_process_run",
    "rt_process_replace",
    "rt_env_var",
    "rt_env_current_dir",
    "rt_env_current_exe",
    "rt_env_os",
    "rt_env_arch",
    "rt_path_join",
    "rt_path_is_absolute",
    "rt_path_part",
    "rt_path_split_list",
    "rt_os_error_kind",
    "rt_os_error_message",
];

pub fn resolve_module(module: &Module, reporter: &mut Reporter) -> Result<(), ResolveError> {
    resolve_module_with_imports(module, &HashSet::new(), reporter)
}

const RESERVED_PRELUDE_NAMES: &[&str] = &["Ok", "Err", "Some", "None"];

fn check_reserved_name(name: &str, span: Span, reporter: &mut Reporter) {
    if RESERVED_PRELUDE_NAMES.contains(&name) {
        reporter.push(Diagnostic::error(
            "PACO-E0379",
            span,
            format!("`{name}` is a prelude name used in patterns and by `?`; choose another name"),
        ));
    }
}

fn check_reserved_pattern(pattern: &Pat, reporter: &mut Reporter) {
    match pattern {
        Pat::Ident(name, span) | Pat::Binding { name, span, .. } => check_reserved_name(name, *span, reporter),
        Pat::Or(alternatives, _) | Pat::Tuple(alternatives, _) => {
            for alternative in alternatives {
                check_reserved_pattern(alternative, reporter);
            }
        }
        Pat::Enum { fields, .. } => {
            for field in fields {
                check_reserved_pattern(field, reporter);
            }
        }
        Pat::Struct { fields, .. } => {
            for (_, field) in fields {
                check_reserved_pattern(field, reporter);
            }
        }
        Pat::Reference { pattern, .. } => check_reserved_pattern(pattern, reporter),
        Pat::Range { start, end, .. } => {
            check_reserved_pattern(start, reporter);
            check_reserved_pattern(end, reporter);
        }
        Pat::Wildcard(_) | Pat::Literal(_, _) | Pat::Splice(..) => {}
    }
}

/// Reports every declaration that takes one of the four names reserved for
/// the prelude's `Option`/`Result` variants.
fn check_reserved_declarations(module: &Module, reporter: &mut Reporter) {
    for item in &module.items {
        match item {
            Item::Fn(function) => {
                check_reserved_name(&function.name, function.span, reporter);
                if function.name == OFFSET_OF {
                    reporter.push(Diagnostic::error(
                        "PACO-E0379",
                        function.span,
                        "`offset_of` is a prelude function whose argument is the name of a field; choose another name",
                    ));
                }
            }
            Item::Const(decl) => check_reserved_name(&decl.name, decl.span, reporter),
            Item::Struct(decl) => {
                check_reserved_name(&decl.name, decl.span, reporter);
                for param in &decl.generics {
                    check_reserved_name(&param.name, param.span, reporter);
                }
            }
            Item::Enum(decl) => {
                check_reserved_name(&decl.name, decl.span, reporter);
                for param in &decl.generics {
                    check_reserved_name(&param.name, param.span, reporter);
                }
                let prelude_enum = match decl.name.as_str() {
                    "Option" => decl.variants.iter().map(|variant| variant.name.as_str()).eq(["Some", "None"]),
                    "Result" => decl.variants.iter().map(|variant| variant.name.as_str()).eq(["Ok", "Err"]),
                    _ => false,
                };
                for variant in &decl.variants {
                    if !prelude_enum {
                        check_reserved_name(&variant.name, variant.span, reporter);
                    }
                }
            }
            Item::Trait(decl) => {
                check_reserved_name(&decl.name, decl.span, reporter);
                for param in &decl.generics {
                    check_reserved_name(&param.name, param.span, reporter);
                }
                for method in &decl.methods {
                    for param in &method.generics {
                        check_reserved_name(&param.name, param.span, reporter);
                    }
                }
            }
            Item::Methods(block) => {
                for param in &block.generics {
                    check_reserved_name(&param.name, param.span, reporter);
                }
            }
            Item::Extern(block) => {
                for function in &block.functions {
                    check_reserved_name(&function.name, function.span, reporter);
                }
            }
            Item::Use(_) => {}
        }
    }
}

/// Same as [`resolve_module`], but `imported_names` (qualified or bare
/// function names) are also treated as known.
pub fn resolve_module_with_imports(
    module: &Module,
    imported_names: &HashSet<String>,
    reporter: &mut Reporter,
) -> Result<(), ResolveError> {
    check_reserved_declarations(module, reporter);
    let mut functions = module
        .items
        .iter()
        .filter_map(|item| match item {
            Item::Fn(function) => Some(function.name.clone()),
            Item::Const(decl) => Some(decl.name.clone()),
            Item::Struct(decl) => Some(decl.name.clone()),
            Item::Enum(decl) => Some(decl.name.clone()),
            _ => None,
        })
        .collect::<HashSet<_>>();
    for item in &module.items {
        if let Item::Extern(block) = item {
            functions.extend(block.functions.iter().map(|function| function.name.clone()));
        }
        if let Item::Enum(decl) = item {
            // A bare variant name is a constructor, like `Ok(..)`: the type
            // checker resolves which enum declares it.
            functions.extend(decl.variants.iter().map(|variant| variant.name.clone()));
        }
    }
    functions.extend(imported_names.iter().cloned());

    let mut locals = Locals::default();
    Resolver { functions: &functions, reporter: Some(reporter), locals: &mut locals, scopes: Vec::new() }
        .module(module);

    if reporter.has_errors() { Err(ResolveError) } else { Ok(()) }
}

/// A binding introduced by a `let`, parameter, pattern, closure parameter or
/// `select` arm. Every occurrence of the binding's name that refers to it
/// maps to the same id; shadowing bindings get distinct ids.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct LocalId(pub u32);

/// Maps each identifier occurrence (binding site or use, keyed by name and
/// span so it survives AST clones) to the local binding it denotes.
#[derive(Clone, Debug, Default)]
pub struct Locals {
    occurrences: HashMap<Span, Vec<(String, LocalId)>>,
    count: u32,
}

impl Locals {
    pub fn get(&self, name: &str, span: Span) -> Option<LocalId> {
        self.occurrences.get(&span)?.iter().find(|(bound, _)| bound == name).map(|(_, id)| *id)
    }

    /// Every occurrence, in no particular order.
    pub fn occurrences(&self) -> impl Iterator<Item = (&str, Span, LocalId)> {
        self.occurrences
            .iter()
            .flat_map(|(&span, entries)| entries.iter().map(move |(name, id)| (name.as_str(), span, *id)))
    }

    /// The local an `Expr::Ident` refers to, if it names one.
    pub fn expr(&self, expr: &Expr) -> Option<LocalId> {
        match expr {
            Expr::Ident(name, span) => self.get(name, *span),
            _ => None,
        }
    }

    /// The local a `Pat::Ident` or `Pat::Binding` introduces.
    pub fn pat(&self, pat: &Pat) -> Option<LocalId> {
        match pat {
            Pat::Ident(name, span) | Pat::Binding { name, span, .. } => self.get(name, *span),
            _ => None,
        }
    }

    /// Resolves the locals of every function body in `module`.
    pub fn add_module(&mut self, module: &Module) {
        Resolver { functions: &HashSet::new(), reporter: None, locals: self, scopes: Vec::new() }.module(module);
    }

    fn intern(&mut self, name: &str, span: Span) -> LocalId {
        if let Some(id) = self.get(name, span) {
            return id;
        }
        let id = LocalId(self.count);
        self.count += 1;
        self.record(name, span, id);
        id
    }

    fn record(&mut self, name: &str, span: Span, id: LocalId) {
        let entries = self.occurrences.entry(span).or_default();
        match entries.iter_mut().find(|(bound, _)| bound == name) {
            Some(entry) => entry.1 = id,
            None => entries.push((name.to_string(), id)),
        }
    }
}

pub fn resolve_locals<'a>(modules: impl IntoIterator<Item = &'a Module>) -> Locals {
    let mut locals = Locals::default();
    for module in modules {
        locals.add_module(module);
    }
    locals
}

type Scope = HashMap<String, Option<LocalId>>;

struct Resolver<'a, 'r> {
    functions: &'a HashSet<String>,
    reporter: Option<&'r mut Reporter>,
    locals: &'a mut Locals,
    scopes: Vec<Scope>,
}

impl Resolver<'_, '_> {
    fn module(&mut self, module: &Module) {
        for item in &module.items {
            match item {
                Item::Fn(function) => self.function(function, &[]),
                Item::Struct(decl) => {
                    self.constants(&decl.consts);
                    for method in &decl.methods {
                        self.function(method, &decl.generics);
                    }
                }
                Item::Enum(decl) => {
                    self.constants(&decl.consts);
                    for method in &decl.methods {
                        self.function(method, &decl.generics);
                    }
                }
                Item::Methods(block) => {
                    self.constants(&block.consts);
                    for method in &block.methods {
                        self.function(method, &block.generics);
                    }
                }
                Item::Const(decl) => self.constants(std::slice::from_ref(decl)),
                Item::Trait(_) | Item::Use(_) | Item::Extern(_) => {}
            }
        }
    }

    /// An initializer has no parameters; a `comptime` block in it can still
    /// bind locals.
    fn constants(&mut self, constants: &[ConstDecl]) {
        for constant in constants {
            self.scopes = vec![Scope::new()];
            self.expr(&constant.value);
            self.scopes.clear();
        }
    }

    fn function(&mut self, function: &FnDecl, owner_params: &[GenericParam]) {
        if function.is_unread {
            return;
        }
        if let Some(reporter) = self.reporter.as_deref_mut() {
            for param in &function.generics {
                check_reserved_name(&param.name, param.span, reporter);
            }
        }
        for param in &function.params {
            self.reserve_pattern(&param.pattern);
        }
        let const_params =
            owner_params.iter().chain(&function.generics).filter(|param| param.is_const() || param.is_dim());
        self.scopes = vec![const_params.map(|param| (param.name.clone(), None)).collect()];
        for param in &function.params {
            self.bind_pattern(&param.pattern, None, &mut HashMap::new());
        }
        self.block(&function.body);
        self.scopes.clear();
    }

    fn block(&mut self, block: &Block) {
        self.scopes.push(Scope::new());
        for statement in &block.stmts {
            match statement {
                Stmt::Let(statement) => self.let_stmt(statement),
                Stmt::Expr(expr) => self.expr(expr),
                Stmt::Item(_) => {}
            }
        }
        if let Some(tail) = &block.tail {
            self.expr(tail);
        }
        self.scopes.pop();
    }

    fn let_stmt(&mut self, statement: &LetStmt) {
        if let Some(value) = &statement.value {
            self.expr(value);
        }
        self.reserve_pattern(&statement.pattern);
        self.bind_pattern(&statement.pattern, None, &mut HashMap::new());
    }

    /// A `let` binding, parameter or closure parameter cannot take a reserved
    /// prelude name. Match patterns are not checked: `None` there is the
    /// prelude variant, not a new binding.
    fn reserve_pattern(&mut self, pattern: &Pat) {
        if let Some(reporter) = self.reporter.as_deref_mut() {
            check_reserved_pattern(pattern, reporter);
        }
    }

    fn ident(&mut self, name: &str, span: Span) {
        match self.scopes.iter().rev().find_map(|scope| scope.get(name)) {
            Some(Some(id)) => self.locals.record(name, span, *id),
            Some(None) => {}
            None => {
                if !self.functions.contains(name)
                    && !PRELUDE_VALUES.contains(&name)
                    && let Some(reporter) = self.reporter.as_deref_mut()
                {
                    reporter.push(Diagnostic::error("PACO-E0201", span, format!("name not found `{name}`")));
                }
            }
        }
    }

    fn expr(&mut self, expr: &Expr) {
        match expr {
            Expr::Literal(_, _) | Expr::Continue(_) => {}
            Expr::Ident(name, span) => self.ident(name, *span),
            Expr::Block(block) | Expr::Unsafe(block, _) => self.block(block),
            Expr::If { condition, then_branch, else_branch, .. } => {
                self.expr(condition);
                self.block(then_branch);
                if let Some(else_branch) = else_branch {
                    self.expr(else_branch);
                }
            }
            Expr::Loop { body, .. } => self.block(body),
            Expr::While { condition, body, .. } => {
                self.expr(condition);
                self.block(body);
            }
            Expr::Call { callee, args, .. } => {
                self.expr(callee);
                args.iter().for_each(|arg| self.expr(arg));
            }
            Expr::MethodCall { receiver, args, .. } => {
                self.expr(receiver);
                args.iter().for_each(|arg| self.expr(arg));
            }
            Expr::AssociatedCall { args, .. } | Expr::Tuple(args, _) | Expr::Array(args, _) => {
                args.iter().for_each(|arg| self.expr(arg));
            }
            Expr::Binary { left, right, .. } => {
                self.expr(left);
                self.expr(right);
            }
            Expr::Assign { target, value, .. } => {
                self.expr(target);
                self.expr(value);
            }
            Expr::Field { base, .. } => self.expr(base),
            Expr::Index { base, index, .. } => {
                self.expr(base);
                index.iter().for_each(|index| self.expr(index));
            }
            Expr::Return(value, _) | Expr::Break(value, _) => {
                if let Some(value) = value {
                    self.expr(value);
                }
            }
            Expr::Match { scrutinee, arms, .. } => {
                self.expr(scrutinee);
                for arm in arms {
                    self.scopes.push(Scope::new());
                    self.bind_pattern(&arm.pattern, None, &mut HashMap::new());
                    if let Some(guard) = &arm.guard {
                        self.expr(guard);
                    }
                    self.expr(&arm.body);
                    self.scopes.pop();
                }
            }
            Expr::Closure { params, body, .. } => {
                self.scopes.push(Scope::new());
                for param in params {
                    self.reserve_pattern(&param.pattern);
                    self.bind_pattern(&param.pattern, None, &mut HashMap::new());
                }
                self.expr(body);
                self.scopes.pop();
            }
            Expr::Unary { expr, .. }
            | Expr::Spawn { expr, .. }
            | Expr::Comptime { expr, .. }
            | Expr::Splice(expr, _)
            | Expr::Borrow { expr, .. }
            | Expr::ArrayRepeat { value: expr, .. }
            | Expr::Try { expr, .. }
            | Expr::Cast { expr, .. }
            | Expr::Yield(expr, _) => self.expr(expr),
            // A `quote { .. }` template belongs to the generated code's own
            // future scope; only its splice points reference this one.
            Expr::Quote(body, _) => self.quote_splices(body),
            Expr::Select { arms, default, .. } => {
                for arm in arms {
                    self.scopes.push(Scope::new());
                    match arm.waits_for() {
                        Some(SelectOperation::Timeout { limit }) => self.expr(limit),
                        _ => self.expr(&arm.operation),
                    }
                    if let Some(binding) = &arm.binding {
                        self.reserve_pattern(binding);
                        self.bind_pattern(binding, None, &mut HashMap::new());
                    }
                    self.block(&arm.body);
                    self.scopes.pop();
                }
                if let Some(default) = default {
                    self.block(default);
                }
            }
            Expr::StructLiteral { fields, .. } => fields.iter().for_each(|(_, value)| self.expr(value)),
        }
    }

    /// Binds every name `pattern` introduces. Each alternative of an
    /// or-pattern after the first reuses the first alternative's ids.
    fn bind_pattern(
        &mut self,
        pattern: &Pat,
        alias: Option<&HashMap<String, LocalId>>,
        bound: &mut HashMap<String, LocalId>,
    ) {
        match pattern {
            Pat::Ident(name, span) => self.bind(name, *span, alias, bound),
            Pat::Binding { name, pattern, span } => {
                self.bind(name, *span, alias, bound);
                self.bind_pattern(pattern, alias, bound);
            }
            Pat::Or(alternatives, _) => {
                let mut first = HashMap::new();
                for (index, alternative) in alternatives.iter().enumerate() {
                    if index == 0 {
                        self.bind_pattern(alternative, alias, &mut first);
                    } else {
                        self.bind_pattern(alternative, Some(&first), &mut HashMap::new());
                    }
                }
                bound.extend(first);
            }
            Pat::Tuple(fields, _) | Pat::Enum { fields, .. } => {
                fields.iter().for_each(|field| self.bind_pattern(field, alias, bound));
            }
            Pat::Struct { fields, .. } => fields.iter().for_each(|(_, field)| self.bind_pattern(field, alias, bound)),
            Pat::Range { start, end, .. } => {
                self.bind_pattern(start, alias, bound);
                self.bind_pattern(end, alias, bound);
            }
            Pat::Reference { pattern, .. } => self.bind_pattern(pattern, alias, bound),
            Pat::Wildcard(_) | Pat::Literal(_, _) | Pat::Splice(..) => {}
        }
    }

    fn bind(
        &mut self,
        name: &str,
        span: Span,
        alias: Option<&HashMap<String, LocalId>>,
        bound: &mut HashMap<String, LocalId>,
    ) {
        let id = match alias.and_then(|alias| alias.get(name)) {
            Some(id) => {
                self.locals.record(name, span, *id);
                *id
            }
            None => self.locals.intern(name, span),
        };
        bound.insert(name.to_string(), id);
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name.to_string(), Some(id));
        }
    }

    fn quote_splices(&mut self, body: &QuoteBody) {
        struct SpliceResolver<'s, 'a, 'r> {
            resolver: &'s mut Resolver<'a, 'r>,
        }
        impl Visit for SpliceResolver<'_, '_, '_> {
            fn visit_expr(&mut self, expr: &Expr) {
                if let Expr::Splice(inner, _) = expr {
                    self.resolver.expr(inner);
                    return;
                }
                if let Expr::Call { callee, args, .. } = expr
                    && matches!(callee.as_ref(), Expr::Ident(name, _) if name == "splice_field")
                    && let [base, name] = args.as_slice()
                {
                    self.visit_expr(base);
                    self.resolver.expr(name);
                    return;
                }
                if matches!(expr, Expr::Quote(..)) {
                    return;
                }
                walk_expr(self, expr);
            }
        }
        let mut splices = SpliceResolver { resolver: self };
        paco_syntax::ast::walk_quote_body(&mut splices, body);
        paco_syntax::ast::visit_template_ty_splices(body, &mut |splice| self.expr(splice));
    }
}
