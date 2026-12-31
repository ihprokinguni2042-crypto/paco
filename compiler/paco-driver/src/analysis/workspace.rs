//! The programs an editor's files belong to, each analysed once for each
//! change, and the questions that need more than one of them.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;

use paco_diag::Severity;
use paco_span::{FileId, Span};

use super::{Analysis, Def, DefId, Kind, OpenFiles, Use, analyze, canonical, same_module_files};
use crate::{declared_module, is_test_file, parent_dir, project_root};

/// Bytes of a file of the project.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct FileRange {
    pub(crate) path: PathBuf,
    pub(crate) start: usize,
    pub(crate) end: usize,
}

/// Bytes of a file to replace.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct FileEdit {
    pub(crate) range: FileRange,
    pub(crate) replacement: String,
}

pub(crate) struct Program {
    pub(crate) analysis: Analysis,
    /// Each file's canonical path, by its number in the program.
    pub(crate) files: Vec<PathBuf>,
}

impl Program {
    /// A file of the prelude is read twice when it is also the entry, and only
    /// the second reading was analysed.
    pub(crate) fn file(&self, path: &Path) -> Option<FileId> {
        let at = self.files.iter().rposition(|file| file == path)?;
        u32::try_from(at).ok().map(FileId::new)
    }

    pub(crate) fn text(&self, file: FileId) -> &str {
        self.analysis.sources.source(file).unwrap_or("")
    }

    /// The bytes of its file that a diagnostic is about.
    pub(crate) fn span(&self, span: Span) -> super::Place {
        let span = self.analysis.sources.in_file(span).unwrap_or(span);
        super::Place { file: span.file_id(), start: span.start(), end: span.end() }
    }

    pub(crate) fn range(&self, place: super::Place) -> FileRange {
        FileRange { path: self.files[place.file.index()].clone(), start: place.start, end: place.end }
    }

    /// What the name at `offset` means. A shorthand field means two things,
    /// and the variable comes last.
    pub(crate) fn uses_at(&self, file: FileId, offset: usize) -> Vec<&Use> {
        self.analysis.index.uses_at(file, offset).collect()
    }

    pub(crate) fn def(&self, id: DefId) -> &Def {
        &self.analysis.index.defs[id]
    }

    fn def_named_at(&self, range: &FileRange) -> Option<DefId> {
        let defs = self.analysis.index.defs.iter();
        defs.enumerate()
            .find(|(_, def)| {
                def.place.start == range.start
                    && def.place.end == range.end
                    && self.files[def.place.file.index()] == range.path
            })
            .map(|(id, _)| id)
    }

    /// What `name` already means where `def` is named, when `def` is named
    /// without its owner. A field or a method can't hide anything else.
    fn name_taken(&self, def: DefId, name: &str) -> Option<&str> {
        let index = &self.analysis.index;
        if matches!(self.def(def).kind, Kind::Field | Kind::Method | Kind::Variant | Kind::AssocType) {
            let owner = self.def(def).owner?;
            let taken = index.defs.iter().find(|other| other.owner == Some(owner) && other.name == name);
            return taken.map(|taken| taken.path.as_str());
        }
        if paco_resolve::is_built_in(name) {
            return Some("a built-in function");
        }
        let prelude = index.prelude.map(|at| &index.modules[at]);
        let taken = index.uses_of(def).find_map(|used| {
            let module = index.modules.iter().find(|module| module.files.contains(&used.place.file));
            let mut items = module.into_iter().chain(prelude).filter_map(|module| module.items.get(name));
            items.next().map(|id| self.def(*id)).or_else(|| {
                let inside = |scope: &super::Place| scope.touches(used.place.file, used.place.start);
                index.defs.iter().find(|other| other.name == name && other.scope.as_ref().is_some_and(inside))
            })
        });
        taken.map(|taken| taken.path.as_str())
    }

    fn errors(&self) -> Vec<String> {
        let errors = self.analysis.diagnostics.iter().filter(|found| found.severity() == Severity::Error);
        errors.map(|found| found.primary().message.clone()).collect()
    }
}

/// Where a definition is used, and how.
pub(crate) struct Reference {
    pub(crate) range: FileRange,
    pub(crate) kind: super::UseKind,
    pub(crate) shorthand: Shorthand,
}

/// What a word means besides the definition it refers to.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Shorthand {
    No,
    /// `P { x }`, and the definition is the field.
    Field,
    /// `P { x }`, and the definition is the variable.
    Variable,
}

#[derive(Default)]
pub(crate) struct Workspace {
    open: OpenFiles,
    /// By the file each is analysed from. A failed analysis keeps its reason.
    programs: HashMap<PathBuf, Rc<Result<Program, String>>>,
}

impl Workspace {
    /// The text of a document, or of the file on disk when it isn't open.
    pub(crate) fn current_text(&self, path: &Path) -> String {
        super::read_open(&self.open, path).unwrap_or_default()
    }

    pub(crate) fn open(&self) -> &OpenFiles {
        &self.open
    }

    /// Takes the text of a document, or forgets it when it was closed.
    pub(crate) fn set_text(&mut self, path: &Path, text: Option<String>) {
        let open = Rc::make_mut(&mut self.open);
        match text {
            Some(text) => open.insert(path.to_path_buf(), text),
            None => open.remove(path),
        };
        self.forget_programs();
    }

    /// After a change to a file, any program may import something else.
    pub(crate) fn forget_programs(&mut self) {
        self.programs.clear();
    }

    /// The errors of the programs analysed so far. One in a file that several
    /// share counts once.
    pub(crate) fn error_count(&self) -> usize {
        let programs = self.programs.values().filter_map(|program| program.as_ref().as_ref().ok());
        let places: HashSet<_> = programs
            .flat_map(|program| {
                let errors = program.analysis.diagnostics.iter().filter(|found| found.severity() == Severity::Error);
                errors.map(|found| {
                    let place = program.span(found.primary().span);
                    (program.files.get(place.file.index()), place.start, found.code())
                })
            })
            .collect();
        places.len()
    }

    /// The analysis that starts at `entry`.
    pub(crate) fn program(&mut self, entry: &Path) -> Rc<Result<Program, String>> {
        if let Some(program) = self.programs.get(entry) {
            return program.clone();
        }
        let program = analyze(entry, &self.open).map(|analysis| {
            let files = (0..).map_while(|file| analysis.sources.file_name(FileId::new(file)).map(Path::new));
            let files = files.map(canonical).collect();
            Program { analysis, files }
        });
        let program = Rc::new(program);
        self.programs.insert(entry.to_path_buf(), program.clone());
        program
    }

    /// The program that has the most to say about `path`: the project's own
    /// when it reaches the file, else the one of the file's module.
    pub(crate) fn program_of(&mut self, path: &Path) -> (PathBuf, Rc<Result<Program, String>>) {
        let entry = self.entry_of(path);
        let program = self.program(&entry);
        (entry, program)
    }

    fn entry_of(&mut self, path: &Path) -> PathBuf {
        let dir = parent_dir(path);
        let Some(root) = project_root(dir).filter(|_| !is_test_file(path)) else { return path.to_path_buf() };
        if let Some(entry) = root_entry(&root)
            && (root == dir || self.program(&entry).as_ref().as_ref().is_ok_and(|program| program.file(path).is_some()))
        {
            return entry;
        }
        let text = super::read_open(&self.open, path).unwrap_or_default();
        let mut files = same_module_files(path, declared_module(&text).as_deref());
        files.push(path.to_path_buf());
        files.into_iter().min().unwrap_or_else(|| path.to_path_buf())
    }

    /// Every program that may use what `path` declares: those of the files of
    /// its project, tests included.
    pub(crate) fn programs_around(&mut self, path: &Path) -> Vec<Rc<Result<Program, String>>> {
        let mut files = Vec::new();
        match project_root(parent_dir(path)) {
            Some(root) => collect_files(&canonical(&root), &mut files),
            None => files.push(path.to_path_buf()),
        }
        self.programs_with(&files)
    }

    /// The programs that have the files below the directory `dir`.
    pub(crate) fn programs_in(&mut self, dir: &Path) -> Vec<Rc<Result<Program, String>>> {
        let mut files = Vec::new();
        collect_files(dir, &mut files);
        self.programs_with(&files)
    }

    fn programs_with(&mut self, files: &[PathBuf]) -> Vec<Rc<Result<Program, String>>> {
        let mut entries: Vec<PathBuf> = files.iter().map(|file| self.entry_of(file)).collect();
        entries.sort();
        entries.dedup();
        entries.iter().map(|entry| self.program(entry)).collect()
    }

    /// Every use of the definition named at `def`, its own name included, as
    /// the file `from` asks: what its project doesn't declare is looked for in
    /// the project, not in the library that has it.
    pub(crate) fn references(&mut self, def: &FileRange, from: &Path) -> Vec<Reference> {
        let mut found: BTreeMap<FileRange, Reference> = BTreeMap::new();
        // A file outside of every project is one by itself.
        let project = project_root(parent_dir(from)).map_or_else(|| from.to_path_buf(), |root| canonical(&root));
        let project = Some(project).filter(|root| !def.path.starts_with(root));
        for program in self.programs_around(if project.is_some() { from } else { &def.path }) {
            let Ok(program) = program.as_ref() else { continue };
            let Some(id) = program.def_named_at(def) else { continue };
            let index = &program.analysis.index;
            for used in index.uses_of(id) {
                let both =
                    index.uses.iter().any(|other| other.place == used.place && other.shorthand != used.shorthand);
                let shorthand = match (used.shorthand, both) {
                    (true, _) => Shorthand::Field,
                    (false, true) => Shorthand::Variable,
                    (false, false) => Shorthand::No,
                };
                let range = program.range(used.place);
                if range != *def && project.as_ref().is_some_and(|root| !range.path.starts_with(root)) {
                    continue;
                }
                found.entry(range.clone()).or_insert(Reference { range, kind: used.kind, shorthand });
            }
        }
        found.into_values().collect()
    }

    /// The edits that rename the definition named at `def`. It analyses the
    /// project as it would be, and refuses when a name would mean another
    /// thing or something would no longer compile.
    pub(crate) fn rename(&mut self, def: &FileRange, kind: Kind, new_name: &str) -> Result<Vec<FileEdit>, String> {
        if !crate::is_identifier(new_name) {
            return Err(format!("`{new_name}` is not a valid name"));
        }
        if kind == Kind::Module {
            return Err("a module is named by its directory or file: rename that".to_string());
        }
        let root = project_root(parent_dir(&def.path));
        let is_ours = match &root {
            Some(root) => def.path.starts_with(root),
            None => !def.path.starts_with(canonical(&crate::stdlib_root())),
        };
        if !is_ours {
            return Err("it is defined outside of this project".to_string());
        }
        let references = self.references(def, &def.path);
        let old_name = super::read_open(&self.open, &def.path)
            .and_then(|text| text.get(def.start..def.end).map(str::to_string))
            .unwrap_or_default();
        if old_name == "self" || references.is_empty() {
            return Err("this name can't be changed".to_string());
        }
        if old_name == new_name {
            return Ok(Vec::new());
        }
        let edits: Vec<FileEdit> = references
            .iter()
            .filter(|found| {
                super::read_open(&self.open, &found.range.path)
                    .is_some_and(|text| text.get(found.range.start..found.range.end) == Some(old_name.as_str()))
            })
            .map(|found| FileEdit {
                range: found.range.clone(),
                replacement: match found.shorthand {
                    Shorthand::No => new_name.to_string(),
                    Shorthand::Field => format!("{new_name}: {old_name}"),
                    Shorthand::Variable => format!("{old_name}: {new_name}"),
                },
            })
            .collect();
        if let Some(outside) =
            edits.iter().find(|edit| root.as_ref().is_some_and(|root| !edit.range.path.starts_with(root)))
        {
            return Err(format!("it is also used in `{}`, outside of this project", outside.range.path.display()));
        }
        for program in self.programs_around(&def.path) {
            let Ok(program) = program.as_ref() else { continue };
            if let Some(taken) = program.def_named_at(def).and_then(|id| program.name_taken(id, new_name)) {
                return Err(format!("`{new_name}` already names something where this name is used: {taken}"));
            }
        }
        self.try_rename(def, new_name, &edits)?;
        Ok(edits)
    }

    /// Fails when `edits` would change more than a name.
    fn try_rename(&mut self, def: &FileRange, new_name: &str, edits: &[FileEdit]) -> Result<(), String> {
        let before = self.programs_around(&def.path);
        let mut after = Workspace { open: self.open.clone(), programs: HashMap::new() };
        let paths: HashSet<&PathBuf> = edits.iter().map(|edit| &edit.range.path).collect();
        for path in paths {
            let text = super::read_open(&self.open, path).unwrap_or_default();
            let edits = edits.iter().filter(|edit| edit.range.path == *path);
            Rc::make_mut(&mut after.open).insert(path.clone(), apply(&text, edits));
        }
        let moved = |range: &FileRange, name: &str| {
            let earlier = edits.iter().filter(|edit| edit.range.path == range.path && edit.range.start < range.start);
            let start =
                earlier.fold(range.start, |at, edit| at + edit.replacement.len() - (edit.range.end - edit.range.start));
            FileRange { path: range.path.clone(), start, end: start + name.len() }
        };
        let expected: HashSet<FileRange> = edits
            .iter()
            .map(|edit| {
                let skipped = edit.replacement.len() - new_name.len();
                let mut range = moved(&edit.range, new_name);
                // `old: new` keeps the word that isn't renamed in front.
                if skipped > 0 && edit.replacement.ends_with(&format!(": {new_name}")) {
                    range.start += skipped;
                    range.end += skipped;
                }
                range
            })
            .collect();
        let renamed = moved(def, new_name);
        let now = after.programs_around(&def.path);
        let count = |programs: &[Rc<Result<Program, String>>]| -> usize {
            programs.iter().map(|program| program.as_ref().as_ref().map_or(1, |program| program.errors().len())).sum()
        };
        if count(&now) > count(&before) {
            let known: HashSet<String> =
                before.iter().filter_map(|program| program.as_ref().as_ref().ok()).flat_map(Program::errors).collect();
            let errors = now.iter().filter_map(|program| program.as_ref().as_ref().ok()).flat_map(Program::errors);
            let error = errors.into_iter().find(|error| !known.contains(error)).unwrap_or_default();
            return Err(format!("the name `{new_name}` would break the program: {error}"));
        }
        let written: HashSet<FileRange> = after
            .references(&renamed, &renamed.path)
            .into_iter()
            .filter(|found| {
                let text = after.open.get(&found.range.path);
                text.is_none_or(|text| text.get(found.range.start..found.range.end) == Some(new_name))
            })
            .map(|found| found.range)
            .collect();
        if written != expected {
            return Err(format!("`{new_name}` already means something else where this name is used"));
        }
        Ok(())
    }
}

/// `text` with `edits` made, which don't overlap.
pub(crate) fn apply<'e>(text: &str, edits: impl Iterator<Item = &'e FileEdit>) -> String {
    let mut edits: Vec<&FileEdit> = edits.collect();
    edits.sort_by_key(|edit| edit.range.start);
    let mut out = String::with_capacity(text.len());
    let mut at = 0;
    for edit in edits {
        out.push_str(&text[at..edit.range.start]);
        out.push_str(&edit.replacement);
        at = edit.range.end;
    }
    out.push_str(&text[at..]);
    out
}

/// The file a project's own program is analysed from. Every file next to
/// `paco.mod` is part of it.
fn root_entry(root: &Path) -> Option<PathBuf> {
    let main = root.join("main.paco");
    if main.is_file() {
        return Some(main);
    }
    let files = std::fs::read_dir(root).ok()?.filter_map(|entry| entry.ok().map(|entry| entry.path()));
    files.filter(|path| path.extension().is_some_and(|ext| ext == "paco") && !is_test_file(path)).min()
}

fn collect_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else { return };
    for entry in entries.flatten() {
        let path = entry.path();
        let is_hidden = entry.file_name().to_string_lossy().starts_with('.');
        match entry.file_type() {
            // Another project in the same repository has programs of its own.
            Ok(kind) if kind.is_dir() && !is_hidden && !path.join("paco.mod").is_file() => collect_files(&path, out),
            Ok(kind) if kind.is_file() && path.extension().is_some_and(|ext| ext == "paco") => out.push(path),
            _ => {}
        }
    }
}
