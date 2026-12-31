//! A program as an editor or an agent asks about it: what each name means and
//! what each expression is, with errors or without.
//!
//! It runs the passes of `paco check` on the same loader, so both report the
//! same diagnostics, with three differences: the text of an open document wins
//! over the file on disk, a statement or an import with an error is left out
//! instead of ending the analysis, and the passes after an error still run, in
//! silence, for what they find out about the rest.

pub(crate) mod complete;
mod cursor;
mod index;
pub(crate) mod workspace;

use std::cell::RefCell;
use std::collections::HashMap;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};
use std::rc::Rc;

use paco_diag::{Diagnostic, Reporter};
use paco_span::{FileId, SourceMap};
use paco_syntax::ast::{FnDecl, Module, MutVisit, Ty};
use paco_types::offered::Offered;

use super::{
    CheckedProgram, DiscoveredFile, ParsedFile, ProjectManifest, apply_stdlib_method_hint,
    apply_tensor_missing_library_hint, check_compiler_version, declared_module, dependency_order, derived_items,
    discover_used_files, evaluate_comptime, is_integration_test_file, is_prelude_file, is_test_file, load_prelude,
    load_project_manifest, lowering, merge_project_siblings, merge_test_items, or_current, parent_dir, parse_file,
    project_root, report_unimported_modules, resolve_array_lengths, resolve_names_from_imports, stdlib_root,
    tested_files, unique_names, validate_test_attribute_placement, visible_imports,
};

pub(crate) use index::{Def, DefId, Index, Kind, Place, Use, UseKind, type_text};

/// The text of the documents an editor has open, by canonical path.
pub(crate) type OpenFiles = Rc<HashMap<PathBuf, String>>;

thread_local! {
    /// Set while an analysis runs on this thread.
    static OPEN_FILES: RefCell<Option<OpenFiles>> = const { RefCell::new(None) };
}

/// Whether the loader works for an analysis, which goes on after an error.
pub(crate) fn is_running() -> bool {
    OPEN_FILES.with_borrow(Option::is_some)
}

/// The text of a file, as its open document has it when there is one.
pub(crate) fn read_source(path: &Path) -> std::io::Result<String> {
    let open = OPEN_FILES.with_borrow(|files| {
        let files = files.as_ref().filter(|files| !files.is_empty())?;
        files.get(&canonical(path)).cloned()
    });
    open.map_or_else(|| std::fs::read_to_string(path), Ok)
}

/// The text of the file at the canonical `path`, open or on disk.
pub(crate) fn read_open(open: &OpenFiles, path: &Path) -> Option<String> {
    open.get(path).cloned().or_else(|| std::fs::read_to_string(path).ok())
}

/// `path` with its links followed. A file that isn't on disk yet keeps its name.
pub(crate) fn canonical(path: &Path) -> PathBuf {
    std::fs::canonicalize(path).unwrap_or_else(|_| {
        let parent = std::fs::canonicalize(or_current(parent_dir(path)));
        match (parent, path.file_name()) {
            (Ok(parent), Some(name)) => parent.join(name),
            _ => path.to_path_buf(),
        }
    })
}

pub(crate) struct Analysis {
    pub(crate) sources: SourceMap,
    /// In the order `paco check` finds them.
    pub(crate) diagnostics: Vec<Diagnostic>,
    pub(crate) index: Index,
    /// Whether an error in the syntax or in an import kept the later passes from
    /// reporting theirs.
    pub(crate) stopped: bool,
    /// The fields and methods of the value before the cursor of an editor.
    pub(crate) offered: Vec<Offered>,
}

/// Analyses the program `file` is the entry of, with its tests when it is a
/// test file. `Err` is what stops even that, such as a file that can't be read.
pub(crate) fn analyze(file: &Path, open: &OpenFiles) -> Result<Analysis, String> {
    analyze_in(file, open, Extent::Whole)
}

/// How much of a program an analysis is about. A place is a file by its
/// canonical path, and a byte.
#[derive(Clone, Copy)]
pub(crate) enum Extent<'a> {
    Whole,
    /// Only what can be written at the cursor of an editor. The bodies of the
    /// other functions are left empty, no module but the entry is checked, and
    /// the diagnostics mean nothing.
    Near(&'a Path, usize),
    /// The errors in the functions at these places and outside of functions.
    /// The other bodies aren't checked, and nothing runs at compile time.
    Around(&'a [(PathBuf, usize)]),
}

pub(crate) fn analyze_in(file: &Path, open: &OpenFiles, extent: Extent<'_>) -> Result<Analysis, String> {
    struct Running(Option<OpenFiles>);
    impl Drop for Running {
        fn drop(&mut self) {
            OPEN_FILES.set(self.0.take());
        }
    }
    let _running = Running(OPEN_FILES.replace(Some(open.clone())));
    let mut sources = SourceMap::new();
    let mut reporter = Reporter::new();
    let (module, heads, entry_dir) = load_entry(file, &mut sources, &mut reporter)?;
    check(module, &heads, file, &entry_dir, sources, reporter, extent)
}

type Entry = (Module, Vec<(String, paco_span::Span)>, PathBuf);

/// The entry module with the files that are part of it, and the directory its
/// `use`s start from.
fn load_entry(file: &Path, sources: &mut SourceMap, reporter: &mut Reporter) -> Result<Entry, String> {
    let ParsedFile { module, qualified_heads: heads, .. } = parse_file(file, sources, reporter)?;
    let dir = parent_dir(file).to_path_buf();
    if !is_test_file(file) {
        let (mut module, mut heads) = merge_project_siblings(file, module, heads, sources, reporter)?;
        for part in same_module_files(file, module.name.as_ref().map(|decl| decl.name.as_str())) {
            let part = parse_file(&part, sources, reporter)?;
            module.items.extend(part.module.items);
            heads.extend(part.qualified_heads);
        }
        return Ok((module, heads, dir));
    }
    let root = project_root(&dir).unwrap_or_else(|| dir.clone());
    if is_integration_test_file(file, &root) {
        return Ok((module, heads, or_current(&root).to_path_buf()));
    }
    let mut heads = heads;
    let mut merged = Module { name: None, items: Vec::new(), span: module.span };
    let (files, _) = tested_files(file, &module, project_root(&dir).is_some())?;
    for tested in files {
        let tested = parse_file(&tested, sources, reporter)?;
        merged.name = merged.name.or(tested.module.name);
        merged.items.extend(tested.module.items);
        heads.extend(tested.qualified_heads);
    }
    merged.name = merged.name.or(module.name.clone());
    Ok((merge_test_items(merged, module), heads, dir))
}

/// The other files of the module `name` that `file` is part of, when it is in
/// a directory of a project and not at its root, whose files the loader reads.
pub(crate) fn same_module_files(file: &Path, name: Option<&str>) -> Vec<PathBuf> {
    let dir = parent_dir(file);
    let Some(name) = name.filter(|_| project_root(dir).is_some_and(|root| root != dir)) else { return Vec::new() };
    let Ok(entries) = std::fs::read_dir(or_current(dir)) else { return Vec::new() };
    let mut files: Vec<PathBuf> = entries
        .filter_map(|entry| entry.ok().map(|entry| entry.path()))
        .filter(|other| other.extension().is_some_and(|ext| ext == "paco") && !is_test_file(other))
        .filter(|other| other.file_name() != file.file_name())
        .filter(|other| read_source(other).is_ok_and(|text| declared_module(&text).as_deref() == Some(name)))
        .collect();
    files.sort();
    files
}

fn check(
    module: Module,
    heads: &[(String, paco_span::Span)],
    file: &Path,
    entry_dir: &Path,
    mut sources: SourceMap,
    mut reporter: Reporter,
    extent: Extent<'_>,
) -> Result<Analysis, String> {
    let is_near = matches!(extent, Extent::Near(..));
    let project = load_project_manifest(entry_dir);
    check_compiler_version(project.as_ref())?;
    let (mut discovered, uses) =
        discover_used_files(entry_dir, &module, project.as_ref(), &mut sources, &mut reporter)?;
    report_unimported_modules(heads, &module, &discovered, &sources, &mut reporter);
    validate_test_attribute_placement(&module, &sources, &mut reporter);
    for imported in &discovered {
        report_unimported_modules(&imported.qualified_heads, &imported.module, &discovered, &sources, &mut reporter);
        validate_test_attribute_placement(&imported.module, &sources, &mut reporter);
    }
    let prelude = load_prelude(&mut sources)?;
    let (mut module, prelude) =
        if is_prelude_file(file) { (prelude.unwrap_or(module), None) } else { (module, prelude) };
    leave_out_bodies(extent, &sources, &mut module, &mut discovered);
    resolve_array_lengths(&mut module, &mut discovered);
    reporter.write_names(unique_names(&mut module, &uses, &mut discovered, prelude.as_ref()));

    let written: Vec<usize> =
        std::iter::once(module.items.len()).chain(discovered.iter().map(|file| file.module.items.len())).collect();
    let mut passes = Passes { silent: reporter.has_errors(), found: reporter };
    let mut output = lowering::ComptimeOutput::default();
    for index in dependency_order(&discovered) {
        let mut imports = visible_imports(&discovered[index].module, &discovered);
        if discovered[index].qualifier != "core" {
            imports.extend(prelude.as_ref().map(|prelude| (String::new(), prelude)));
        }
        let derived = passes.run(|reporter| derived_items(&discovered[index].module, &imports, reporter, &mut output));
        discovered[index].module.items.extend(derived.and_then(Result::ok).unwrap_or_default());
    }
    let mut imports = visible_imports(&module, &discovered);
    imports.extend(prelude.as_ref().map(|prelude| (String::new(), prelude)));
    let derived = passes.run(|reporter| derived_items(&module, &imports, reporter, &mut output));
    module.items.extend(derived.and_then(Result::ok).unwrap_or_default());

    let path = module_path(file, entry_dir, project.as_ref(), &module);
    let mut index = index::Builder::new(&sources, (&module, &path), &discovered, prelude.as_ref(), &written);
    let mut tasks = Vec::new();
    let mut offered = Vec::new();
    let entry = std::iter::once((None, &module));
    for (position, checked) in entry.chain(discovered.iter().enumerate().map(|(at, file)| (Some(at), &file.module))) {
        if is_near && position.is_some() {
            break;
        }
        let mut imports = visible_imports(checked, &discovered);
        if position.is_none_or(|at| discovered[at].qualifier != "core") {
            imports.extend(prelude.as_ref().map(|prelude| (String::new(), prelude)));
        }
        let resolved = position.is_some()
            || passes
                .run(|reporter| {
                    let names = resolve_names_from_imports(&imports);
                    let resolved = paco_resolve::resolve_module_with_imports(checked, &names, reporter).is_ok();
                    apply_tensor_missing_library_hint(reporter, project.as_ref());
                    resolved
                })
                .unwrap_or(false);
        let mut quiet = Passes { silent: true, found: passes.settings() };
        let types = if resolved { &mut passes } else { &mut quiet };
        let typed = types.run(|reporter| {
            let typed = paco_types::infer_module_partially(checked, &imports, reporter);
            apply_tensor_missing_library_hint(reporter, project.as_ref());
            apply_stdlib_method_hint(reporter);
            (typed, reporter.has_errors())
        });
        let Some((typed, has_errors)) = typed else { continue };
        index.module(position.map_or(0, |at| at + 1), &typed);
        if is_near {
            offered = typed.offered().to_vec();
            continue;
        }
        if resolved && !has_errors {
            let summary =
                passes.run(|reporter| paco_borrow::check_typed_module(checked, &imports, &typed, reporter).ok());
            tasks.extend(summary.flatten().map(|summary| (checked, imports, summary)));
        }
    }
    let index = index.finish();
    let stopped = passes.silent;
    if is_near {
        return Ok(Analysis { sources, diagnostics: Vec::new(), index, stopped, offered });
    }
    let is_whole = matches!(extent, Extent::Whole);
    if is_whole && !passes.found.has_errors() {
        check_tasks(&tasks, prelude.as_ref(), &mut passes);
    }
    drop(tasks);
    let mut program = CheckedProgram { sources, module, reporter: passes.settings(), discovered, prelude, output };
    if is_whole && !passes.found.has_errors() {
        passes.run(|reporter| {
            std::mem::swap(reporter, &mut program.reporter);
            let _ = evaluate_comptime(&mut program, crate::Through::Check);
            std::mem::swap(reporter, &mut program.reporter);
        });
    }
    let diagnostics = passes.found.diagnostics().to_vec();
    Ok(Analysis { sources: program.sources, diagnostics, index, stopped, offered })
}

/// The path a `use` of the entry's own module has: the ones of a standard
/// library's file and of a project's directory are known by where they are.
fn module_path(file: &Path, dir: &Path, project: Option<&Result<ProjectManifest, String>>, module: &Module) -> String {
    let (file, dir) = (canonical(file), canonical(dir));
    if let Ok(inside) = file.strip_prefix(canonical(&stdlib_root())) {
        let name = inside.components().next().map(|name| Path::new(name.as_os_str()).with_extension(""));
        return format!("stdlib::{}", name.unwrap_or_default().display());
    }
    if let Some(Ok(project)) = project
        && let Ok(inside) = dir.strip_prefix(canonical(&project.project_dir))
    {
        let names = inside.components().map(|name| name.as_os_str().to_string_lossy().into_owned());
        return std::iter::once(project.manifest.module.clone()).chain(names).collect::<Vec<_>>().join("/");
    }
    module.name.as_ref().map(|name| name.name.clone()).unwrap_or_default()
}

/// Takes out of the bodies what `extent` says nothing about.
fn leave_out_bodies(extent: Extent<'_>, sources: &SourceMap, module: &mut Module, discovered: &mut [DiscoveredFile]) {
    let place = |(path, offset): (&Path, usize)| {
        let files = (0..).map(FileId::new).map_while(|file| Some((file, sources.file_name(file)?)));
        let file = files.filter(|(_, name)| canonical(Path::new(name)) == path).last()?;
        Some((file.0, offset))
    };
    match extent {
        Extent::Whole => {}
        Extent::Near(path, offset) => {
            let mut others = OtherBodies { sources, cursor: place((path, offset)) };
            others.visit_module_mut(module);
            discovered.iter_mut().for_each(|file| others.visit_module_mut(&mut file.module));
        }
        Extent::Around(places) => {
            let own =
                std::iter::once(&*module).chain(discovered.iter().filter(|file| !file.is_std).map(|it| &it.module));
            // A derive runs functions, which call others.
            if own.flat_map(|module| &module.items).any(crate::bodies::runs_functions) {
                return;
            }
            let places: Vec<_> = places.iter().filter_map(|(path, offset)| place((path, *offset))).collect();
            let is_other = |function: &FnDecl| {
                let span = sources.in_file(function.span).unwrap_or(function.span);
                let has = |(file, offset): &(FileId, usize)| {
                    span.file_id() == *file && span.start() <= *offset && *offset <= span.end()
                };
                !places.iter().any(has)
            };
            crate::bodies::skip(module, &is_other);
            discovered.iter_mut().for_each(|file| crate::bodies::skip(&mut file.module, &is_other));
        }
    }
}

/// Empties the body of each function the cursor isn't in, except the ones
/// that say something about the rest: what runs at compile time, and what
/// only its body says the type of.
struct OtherBodies<'a> {
    sources: &'a SourceMap,
    cursor: Option<(FileId, usize)>,
}

impl MutVisit for OtherBodies<'_> {
    fn visit_fn_decl_mut(&mut self, function: &mut FnDecl) {
        let span = self.sources.in_file(function.span).unwrap_or(function.span);
        let has_cursor = self
            .cursor
            .is_some_and(|(file, offset)| span.file_id() == file && span.start() <= offset && offset <= span.end());
        let is_open = function.return_ty.as_ref().is_some_and(|ty| matches!(ty, Ty::Existential(..)));
        if !has_cursor && !function.is_comptime && !is_open {
            function.body.stmts.clear();
            function.body.tail = None;
        }
    }
}

type Checked<'a> = (&'a Module, Vec<(String, &'a Module)>, paco_borrow::TaskSummary);

/// What a task may capture depends on every module it can reach.
fn check_tasks(checked: &[Checked<'_>], prelude: Option<&Module>, passes: &mut Passes) {
    let of_prelude = prelude.and_then(|prelude| {
        let mut unread = Reporter::new();
        let typed = paco_types::infer_module_with_imports(prelude, &[], &mut unread).ok()?;
        let drops = paco_borrow::analyze_typed_module(prelude, &[], Some(&typed), &mut unread).ok()?;
        Some((prelude, drops.tasks().clone()))
    });
    let modules: Vec<_> = checked
        .iter()
        .map(|(module, imports, tasks)| paco_borrow::TaskModule { module, imports: imports.clone(), tasks })
        .chain(of_prelude.iter().map(|(module, tasks)| paco_borrow::TaskModule { module, imports: Vec::new(), tasks }))
        .collect();
    passes.run(|reporter| paco_borrow::check_task_needs(&modules, reporter));
}

/// Runs each pass on a reporter of its own, so that the errors of one module
/// don't stop the passes over another.
struct Passes {
    found: Reporter,
    /// After a syntax error or an import that names no module, what the later
    /// passes report is a consequence of it.
    silent: bool,
}

impl Passes {
    /// An empty reporter that treats what it gets as `found` does.
    fn settings(&self) -> Reporter {
        let mut reporter = self.found.clone();
        reporter.retain(|_| false);
        reporter
    }

    /// `None` when the pass panicked: it met something only a program with
    /// errors has.
    fn run<T>(&mut self, pass: impl FnOnce(&mut Reporter) -> T) -> Option<T> {
        let mut reporter = self.settings();
        let result = if self.silent || self.found.has_errors() {
            crate::expecting_panics(|| catch_unwind(AssertUnwindSafe(|| pass(&mut reporter))).ok())
        } else {
            Some(pass(&mut reporter))
        };
        if !self.silent {
            reporter.diagnostics().iter().for_each(|found| self.found.push(found.clone()));
        }
        result
    }
}
