//! What an editor offers to write at its cursor.

use std::collections::{BTreeMap, HashSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;

use paco_span::FileId;
use paco_syntax::lex::{TokenKind, lex};
use paco_types::Type;
use paco_types::offered::Offered;

use super::cursor::{self, Cursor, Wanted};
use super::index::{last_segment, owner_name};
use super::{Analysis, Def, DefId, Extent, Kind, OpenFiles, analyze_in, canonical, read_open, same_module_files};
use crate::{declared_module, is_test_file, load_project_manifest, parent_dir, project_root, stdlib_root};

/// Something the editor offers.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Candidate {
    pub(crate) name: String,
    /// `None` for a keyword.
    pub(crate) kind: Option<Kind>,
    pub(crate) signature: String,
    pub(crate) doc: String,
    /// What replaces the word at the cursor.
    pub(crate) text: String,
    /// The ones closest to the cursor come first.
    pub(crate) rank: u8,
    /// The `use` this name needs: where it goes, and its text.
    pub(crate) import: Option<(usize, String)>,
}

impl Candidate {
    fn of(def: &Def) -> Self {
        Self {
            name: def.name.clone(),
            kind: Some(def.kind),
            signature: def.signature.clone(),
            doc: def.doc.clone(),
            text: def.name.clone(),
            rank: 1,
            import: None,
        }
    }

    fn word(name: &str, kind: Option<Kind>) -> Self {
        Self {
            name: name.to_string(),
            kind,
            signature: String::new(),
            doc: String::new(),
            text: name.to_string(),
            rank: 1,
            import: None,
        }
    }
}

pub(crate) struct Completion {
    /// The bytes that the text of the chosen one replaces.
    pub(crate) word: (usize, usize),
    pub(crate) candidates: Vec<Candidate>,
}

const STATEMENTS: &[&str] = &[
    "break", "comptime", "const", "continue", "for", "if", "let", "loop", "match", "return", "select", "spawn",
    "unsafe", "while", "yield",
];
const VALUES: &[&str] = &["comptime", "false", "if", "match", "move", "spawn", "true", "unsafe"];
const ITEMS: &[&str] =
    &["comptime", "const", "enum", "extern", "fn", "iter", "methods", "module", "pub", "struct", "trait", "use"];
const MEMBERS: &[&str] = &["const", "fn", "pub", "type"];
const TYPES: &[&str] = &[
    "bf16", "bool", "char", "dyn", "f16", "f32", "f64", "f8e4m3", "f8e5m2", "fn", "i16", "i32", "i64", "i8", "string",
    "u16", "u32", "u64", "u8",
];
/// The functions no module declares that a program is expected to call.
const BUILT_IN: &[(&str, &str)] = &[
    ("Err", "Err(error: E) -> Result<T, E>"),
    ("None", "None: Option<T>"),
    ("Ok", "Ok(value: T) -> Result<T, E>"),
    ("Some", "Some(value: T) -> Option<T>"),
    ("channel", "fn channel<T>(capacity: i64) -> (Sender<T>, Receiver<T>)"),
    ("panic", "fn panic(message: string) -> !"),
    ("todo", "fn todo(message: string) -> !"),
    ("print", "fn print(value: T)"),
    ("size_of", "fn size_of<T>() -> i64"),
    ("spawn_blocking", "fn spawn_blocking(f: move fn() -> T) -> JoinHandle<T>"),
];

/// What may be written at `offset` of the file at the canonical `path`.
pub(crate) fn complete(open: &OpenFiles, path: &Path, offset: usize) -> Option<Completion> {
    let source = read_open(open, path)?;
    let cursor = cursor::at(&source, offset)?;
    let empty = Completion { word: cursor.word, candidates: Vec::new() };
    if let Wanted::Import(words) = &cursor.wanted {
        return Some(Completion { candidates: importable(path, &source, words), ..empty });
    }
    if let Wanted::Declaration { in_type } = cursor.wanted {
        let words = if in_type { MEMBERS } else { ITEMS };
        return Some(Completion {
            candidates: words.iter().map(|word| Candidate::word(word, None)).collect(),
            ..empty
        });
    }

    let mut repaired = open.clone();
    Rc::make_mut(&mut repaired).insert(path.to_path_buf(), cursor.text.clone());
    let entry = entry_of(path, &source);
    let analysis = analyze_in(&entry, &repaired, Extent::Near(path, cursor.word.0)).ok()?;
    let file = (0..)
        .map(FileId::new)
        .take_while(|file| analysis.sources.file_name(*file).is_some())
        .filter(|file| analysis.sources.file_name(*file).is_some_and(|name| canonical(Path::new(name)) == path))
        .last()?;
    let scope = Scope { analysis: &analysis, file, path, source: &source, cursor: &cursor };
    let mut candidates = scope.candidates();
    candidates.retain(|candidate| !candidate.name.contains("__") && !candidate.name.starts_with("rt_"));
    Some(Completion { candidates, ..empty })
}

/// A file whose analysis has all of the file's module.
fn entry_of(path: &Path, source: &str) -> PathBuf {
    if is_test_file(path) || project_root(parent_dir(path)).is_none_or(|root| root == parent_dir(path)) {
        return path.to_path_buf();
    }
    let mut files = same_module_files(path, declared_module(source).as_deref());
    files.push(path.to_path_buf());
    files.into_iter().min().unwrap_or_else(|| path.to_path_buf())
}

struct Scope<'a> {
    analysis: &'a Analysis,
    file: FileId,
    path: &'a Path,
    source: &'a str,
    cursor: &'a Cursor,
}

impl Scope<'_> {
    fn def(&self, id: DefId) -> &Def {
        &self.analysis.index.defs[id]
    }

    /// The number of the cursor's module.
    fn module(&self) -> usize {
        self.analysis.index.modules.iter().position(|module| module.files.contains(&self.file)).unwrap_or(0)
    }

    /// Whether the cursor's module may name it.
    fn sees(&self, def: &Def) -> bool {
        def.is_pub || self.analysis.index.modules[self.module()].files.contains(&def.place.file)
    }

    fn candidates(&self) -> Vec<Candidate> {
        match &self.cursor.wanted {
            Wanted::Member => self.members(),
            Wanted::Path { last, words } => self.of_path(*last, words),
            Wanted::Pattern { value_end, covered } => self.variants(*value_end, covered),
            Wanted::Field { ty, given } => self.fields(*ty, given),
            Wanted::Type => self.names(true, TYPES),
            Wanted::Expression { starts_statement: true } => self.names(false, STATEMENTS),
            Wanted::Expression { starts_statement: false } => self.names(false, VALUES),
            Wanted::Import(_) | Wanted::Declaration { .. } => Vec::new(),
        }
    }

    /// What the checker offers, with the text of its declaration when it has
    /// one.
    fn offered(&self, offered: &Offered) -> Option<Candidate> {
        let members = self.analysis.index.members.get(last_segment(&offered.owner));
        let Some(&id) = members.and_then(|members| members.get(&offered.name)) else {
            let kind = if offered.is_field { Kind::Field } else { Kind::Method };
            let signature = offered.signature.clone();
            return Some(Candidate { signature, ..Candidate::word(&offered.name, Some(kind)) });
        };
        let def = self.def(id);
        let of_trait = def.owner.is_some_and(|owner| self.def(owner).kind == Kind::Trait);
        (of_trait || self.sees(def)).then(|| {
            // The field of `Pair<i64>` is an `i64`, not a `T`.
            let signature = if offered.is_field { offered.signature.clone() } else { def.signature.clone() };
            Candidate { signature, ..Candidate::of(def) }
        })
    }

    fn members(&self) -> Vec<Candidate> {
        self.analysis.offered.iter().filter_map(|offered| self.offered(offered)).collect()
    }

    /// The items of a module, or the variants, functions and constants of a
    /// type.
    fn of_path(&self, last: (usize, usize), words: &[String]) -> Vec<Candidate> {
        let index = &self.analysis.index;
        let meant = index.uses_at(self.file, last.1).map(|used| used.def).last();
        let module = index.modules.iter().position(|module| meant.is_some() && module.def == meant).or_else(|| {
            let [name] = words else { return None };
            index.modules[self.module()].imports.get(name).copied()
        });
        if let Some(module) = module {
            let items = index.modules[module].items.values().map(|id| self.def(*id));
            return sorted(items.filter(|def| self.sees(def)).map(Candidate::of));
        }
        let name = match meant.map(|id| self.def(id)) {
            Some(def) if def.kind == Kind::TypeParam => return self.of_bounds(def),
            Some(def) => def.name.clone(),
            None if words == ["Self"] => match self.enclosing_type() {
                Some(name) => name,
                None => return Vec::new(),
            },
            None => words.last().cloned().unwrap_or_default(),
        };
        let mut found: BTreeMap<String, Candidate> = BTreeMap::new();
        for id in index.members.get(&name).into_iter().flat_map(|members| members.values()) {
            let def = self.def(*id);
            if self.sees(def) && !has_receiver(def) && !matches!(def.kind, Kind::Field | Kind::AssocType) {
                found.insert(def.name.clone(), Candidate::of(def));
            }
        }
        for offered in &self.analysis.offered {
            if !found.contains_key(&offered.name)
                && let Some(candidate) = self.offered(offered)
            {
                found.insert(offered.name.clone(), candidate);
            }
        }
        found.into_values().collect()
    }

    /// What the traits a type parameter satisfies give `T::`.
    fn of_bounds(&self, param: &Def) -> Vec<Candidate> {
        let bounds = param.signature.split_once(':').map_or("", |(_, bounds)| bounds);
        let members = bounds.split('+').filter_map(|bound| self.analysis.index.members.get(last_segment(bound.trim())));
        let defs = members.flat_map(|members| members.values()).map(|id| self.def(*id));
        sorted(defs.filter(|def| !has_receiver(def)).map(Candidate::of))
    }

    /// The type whose methods the cursor is in.
    fn enclosing_type(&self) -> Option<String> {
        let at = self.cursor.word.0;
        let defs = self.analysis.index.defs.iter();
        let around = defs.filter(|def| {
            matches!(def.kind, Kind::Method | Kind::Struct | Kind::Enum | Kind::Trait)
                && def.whole.touches(self.file, at)
        });
        let innermost = around.min_by_key(|def| def.whole.end - def.whole.start)?;
        match innermost.kind {
            Kind::Method => innermost.path.rsplit("::").nth(1).map(str::to_string),
            _ => Some(innermost.name.clone()),
        }
    }

    /// The type of the expression that ends at `end`.
    fn type_ending(&self, end: usize) -> Option<&Type> {
        let types = self.analysis.index.types.iter();
        let ending = types.filter(|(place, _)| place.file == self.file && place.end == end);
        ending.min_by_key(|(place, _)| place.start).map(|(_, ty)| ty)
    }

    fn variants(&self, value_end: usize, covered: &[String]) -> Vec<Candidate> {
        let index = &self.analysis.index;
        let ty = self.type_ending(value_end).or_else(|| {
            // `match (x) {`
            let inner = self.source.get(..value_end)?.strip_suffix(')')?;
            self.type_ending(inner.trim_end().len())
        });
        let Some(name) = ty.and_then(owner_name) else { return self.names(false, &[]) };
        if name == "bool" {
            let left = ["true", "false"].into_iter().filter(|value| !covered.iter().any(|found| found == value));
            return left.map(|value| Candidate::word(value, None)).collect();
        }
        let members = index.members.get(&name).into_iter().flat_map(|members| members.values());
        let mut variants: Vec<&Def> = members.map(|id| self.def(*id)).filter(|def| def.kind == Kind::Variant).collect();
        variants.sort_by_key(|def| def.place);
        variants
            .into_iter()
            .filter(|def| !covered.contains(&def.name))
            .map(|def| {
                let path = self.written_path(def, &name);
                Candidate { text: format!("{path}{}", bindings(&def.signature)), name: path, ..Candidate::of(def) }
            })
            .collect()
    }

    /// A variant as this module writes it.
    fn written_path(&self, variant: &Def, owner: &str) -> String {
        if matches!(owner, "Option" | "Result") {
            return variant.name.clone();
        }
        let index = &self.analysis.index;
        let here = &index.modules[self.module()];
        let home = index.modules.iter().position(|module| module.files.contains(&variant.place.file));
        let through = here.imports.iter().find(|(_, module)| Some(**module) == home && home != Some(self.module()));
        let module = through.map(|(name, module)| {
            let imports = imports(self.source);
            let path = index.modules[*module].def.map(|def| self.def(def).path.clone()).unwrap_or_default();
            let bound = imports.into_iter().find(|import| import.path == path).map(|import| import.name);
            format!("{}::", bound.unwrap_or_else(|| name.clone()))
        });
        format!("{}{owner}::{}", module.unwrap_or_default(), variant.name)
    }

    fn fields(&self, ty: (usize, usize), given: &[String]) -> Vec<Candidate> {
        let index = &self.analysis.index;
        let named = index.uses_at(self.file, ty.1).last().map(|used| self.def(used.def));
        let name = match named {
            Some(def) => def.name.clone(),
            None if self.source.get(ty.0..ty.1) == Some("Self") => self.enclosing_type().unwrap_or_default(),
            None => return Vec::new(),
        };
        let owner = index.defs.iter().position(|def| match named {
            Some(named) => def.place == named.place,
            None => def.name == name && def.kind == Kind::Struct && def.place.file == self.file,
        });
        let mut fields: Vec<&Def> =
            index.defs.iter().filter(|def| def.kind == Kind::Field && def.owner == owner).collect();
        fields.sort_by_key(|def| def.place);
        let missing = fields.into_iter().filter(|def| self.sees(def) && !given.contains(&def.name));
        missing.map(|def| Candidate { text: format!("{}: ", def.name), ..Candidate::of(def) }).collect()
    }

    /// Every name that means something where the cursor is, or only the types.
    fn names(&self, only_types: bool, words: &[&str]) -> Vec<Candidate> {
        let index = &self.analysis.index;
        let at = self.cursor.word.0;
        let mut found: BTreeMap<String, Candidate> = BTreeMap::new();
        let is_type =
            |def: &Def| matches!(def.kind, Kind::Struct | Kind::Enum | Kind::Trait | Kind::TypeParam | Kind::AssocType);
        // From the innermost, which hides the ones around it.
        let mut locals: Vec<&Def> = index
            .defs
            .iter()
            .filter(|def| def.scope.as_ref().is_some_and(|scope| scope.touches(self.file, at)))
            .filter(|def| def.place.file != self.file || def.place.end <= at || def.kind == Kind::TypeParam)
            .collect();
        locals.sort_by_key(|def| std::cmp::Reverse(def.place.start));
        for def in locals.into_iter().filter(|def| !only_types || is_type(def)) {
            let ty = def.ty.as_ref().map(|ty| format!("{}: {}", def.name, super::type_text(ty)));
            let candidate =
                Candidate { signature: ty.unwrap_or_else(|| def.signature.clone()), rank: 0, ..Candidate::of(def) };
            found.entry(def.name.clone()).or_insert(candidate);
        }
        let here = self.module();
        let prelude = index.prelude.filter(|prelude| *prelude != here);
        for (module, is_own) in [Some((here, true)), prelude.map(|prelude| (prelude, false))].into_iter().flatten() {
            let items = index.modules[module].items.values().map(|id| self.def(*id));
            for def in items.filter(|def| (is_own || def.is_pub) && (!only_types || is_type(def))) {
                found
                    .entry(def.name.clone())
                    .or_insert_with(|| Candidate { rank: if is_own { 1 } else { 2 }, ..Candidate::of(def) });
            }
        }
        let imported = imports(self.source);
        for import in &imported {
            let def = index.modules.iter().filter_map(|module| module.def).map(|id| self.def(id));
            let def = def.into_iter().find(|def| def.path == import.path);
            let candidate = Candidate {
                signature: format!("use {}", import.path),
                doc: def.map(|def| def.doc.clone()).unwrap_or_default(),
                ..Candidate::word(&import.name, Some(Kind::Module))
            };
            found.entry(import.name.clone()).or_insert(candidate);
        }
        if !only_types {
            for (name, signature) in BUILT_IN {
                let kind = if name.starts_with(char::is_uppercase) { Kind::Variant } else { Kind::Function };
                let candidate =
                    Candidate { signature: signature.to_string(), rank: 2, ..Candidate::word(name, Some(kind)) };
                found.entry(name.to_string()).or_insert(candidate);
            }
        }
        for word in words {
            found.entry(word.to_string()).or_insert_with(|| Candidate::word(word, None));
        }
        let known: HashSet<String> = imported.into_iter().map(|import| import.path).collect();
        let at = import_place(self.source);
        for path in modules(self.path, self.source).into_iter().filter(|path| !known.contains(path)) {
            let name = module_name(&path).to_string();
            let import = Some((at.0, format!("{}use {path};{}", at.1, at.2)));
            let signature = format!("use {path}");
            let candidate = Candidate { signature, import, rank: 3, ..Candidate::word(&name, Some(Kind::Module)) };
            found.entry(name).or_insert(candidate);
        }
        found.into_values().collect()
    }
}

fn sorted(candidates: impl Iterator<Item = Candidate>) -> Vec<Candidate> {
    let by_name: BTreeMap<String, Candidate> =
        candidates.map(|candidate| (candidate.name.clone(), candidate)).collect();
    by_name.into_values().collect()
}

fn has_receiver(def: &Def) -> bool {
    let params = def.signature.split_once('(').map_or("", |(_, params)| params);
    let first = params.split([',', ')']).next().unwrap_or("");
    def.kind == Kind::Method
        && first.split_whitespace().last().is_some_and(|word| word.trim_start_matches('&') == "self")
}

/// A pattern for what a variant holds: `(value)`, `(a, b)`, `{ x, y }`.
fn bindings(signature: &str) -> String {
    let Some(at) = signature.find(['(', '{']) else { return String::new() };
    let is_struct = signature[at..].starts_with('{');
    let held = signature[at + 1..].trim_end().trim_end_matches([')', '}', ',']);
    let mut parts = vec![String::new()];
    let mut depth = 0;
    for c in held.chars() {
        match c {
            '(' | '<' | '[' => depth += 1,
            ')' | '>' | ']' => depth -= 1,
            ',' if depth == 0 => {
                parts.push(String::new());
                continue;
            }
            _ => {}
        }
        if let Some(part) = parts.last_mut() {
            part.push(c);
        }
    }
    parts.retain(|part| !part.trim().is_empty());
    if is_struct {
        let names: Vec<&str> = parts.iter().filter_map(|part| part.split(':').next()).map(str::trim).collect();
        return format!(" {{ {} }}", names.join(", "));
    }
    match parts.len() {
        1 => "(value)".to_string(),
        count => {
            let names: Vec<String> = ('a'..='z').take(count).map(String::from).collect();
            format!("({})", names.join(", "))
        }
    }
}

// Modules.

struct Import {
    /// As the `use` writes it.
    path: String,
    /// What the file calls it.
    name: String,
}

fn imports(source: &str) -> Vec<Import> {
    let tokens = lex(source, FileId::ROOT, &mut paco_diag::Reporter::new());
    let mut found = Vec::new();
    for (at, token) in tokens.iter().enumerate() {
        let starts = at == 0 || matches!(tokens[at - 1].kind, TokenKind::Semicolon | TokenKind::RightBrace);
        if token.kind != TokenKind::Use || !starts {
            continue;
        }
        let words = &tokens[at + 1..];
        let end = words.iter().position(|token| token.kind == TokenKind::Semicolon).unwrap_or(0);
        let words = &words[..end];
        let renamed = words.iter().position(|token| token.kind == TokenKind::As);
        let path_end = renamed.unwrap_or(words.len());
        let (Some(first), Some(last)) = (words.first(), words[..path_end].last()) else { continue };
        let path = source[first.span.start()..last.span.end()].to_string();
        let name = renamed.and_then(|at| words.get(at + 1)).unwrap_or(last).lexeme.clone();
        found.push(Import { path, name });
    }
    found
}

fn module_name(path: &str) -> &str {
    path.rsplit([':', '/']).next().unwrap_or(path)
}

/// Where a file with this text gets the `use` of the module `path`, and what
/// is written there.
pub(crate) fn import_edit(source: &str, path: &str) -> (usize, String) {
    let (at, before, after) = import_place(source);
    (at, format!("{before}use {path};{after}"))
}

/// Where another `use` goes, and what is written before and after it.
fn import_place(source: &str) -> (usize, &'static str, &'static str) {
    let tokens = lex(source, FileId::ROOT, &mut paco_diag::Reporter::new());
    let end_after = |kind: TokenKind| {
        let mut ends = tokens.iter().enumerate().filter(|(at, token)| {
            let starts = *at == 0 || matches!(tokens[at - 1].kind, TokenKind::Semicolon | TokenKind::RightBrace);
            token.kind == kind && starts
        });
        let last = ends.next_back()?.0;
        let end = tokens[last..].iter().find(|token| token.kind == TokenKind::Semicolon)?;
        Some(end.span.end())
    };
    match (end_after(TokenKind::Use), end_after(TokenKind::Module)) {
        (Some(end), _) => (end, "\n", ""),
        (None, Some(end)) => (end, "\n\n", ""),
        (None, None) => (paco_span::mark_len(source), "", "\n\n"),
    }
}

/// The path of every module the file at `path` could import: the standard
/// library's, its project's and the dependencies.
fn modules(path: &Path, source: &str) -> Vec<String> {
    let mut found = Vec::new();
    for entry in std::fs::read_dir(stdlib_root()).into_iter().flatten().flatten() {
        if let Some(name) = entry.file_name().to_str().and_then(|name| name.strip_suffix(".paco")) {
            found.push(format!("stdlib::{name}"));
        }
    }
    if let Some(root) = project_root(parent_dir(path))
        && let Some(Ok(project)) = load_project_manifest(parent_dir(path))
    {
        let mut dirs = Vec::new();
        module_dirs(&root, &project.manifest.module, &mut dirs);
        let own = parent_dir(path);
        found.extend(dirs.into_iter().filter(|(dir, _)| dir != own).map(|(_, module)| module));
        found.extend(project.manifest.dependencies.iter().map(|(module, _)| module.clone()));
    }
    let own = declared_module(source);
    let in_stdlib = path.starts_with(canonical(&stdlib_root()));
    found.retain(|module| !in_stdlib || own.as_deref() != Some(module_name(module)));
    found.sort();
    found
}

/// Each directory below `dir` that is a module, with its path.
fn module_dirs(dir: &Path, module: &str, out: &mut Vec<(PathBuf, String)>) {
    for entry in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        let (path, name) = (entry.path(), entry.file_name().to_string_lossy().into_owned());
        if !path.is_dir() || name.starts_with('.') || path.join("paco.mod").is_file() {
            continue;
        }
        let module = format!("{module}/{name}");
        let has_source = std::fs::read_dir(&path).into_iter().flatten().flatten().any(|entry| {
            let file = entry.path();
            file.extension().is_some_and(|ext| ext == "paco") && !is_test_file(&file)
        });
        if has_source {
            out.push((path.clone(), module.clone()));
        }
        module_dirs(&path, &module, out);
    }
}

/// The modules a `use` may name after `words`.
fn importable(path: &Path, source: &str, words: &[String]) -> Vec<Candidate> {
    let known: HashSet<String> = imports(source).into_iter().map(|import| import.path).collect();
    let mut found: BTreeMap<String, Candidate> = BTreeMap::new();
    for module in modules(path, source).into_iter().filter(|module| !known.contains(module)) {
        let parts: Vec<&str> = module.split([':', '/', '.']).filter(|part| !part.is_empty()).collect();
        let rest = match words.len() {
            0 => module.clone(),
            count if parts.len() > count && parts.iter().zip(words).all(|(part, word)| part == word) => {
                let skipped = module.match_indices(parts[count]).find(|(at, _)| {
                    module[..*at].split([':', '/', '.']).filter(|part| !part.is_empty()).count() == count
                });
                skipped.map_or_else(String::new, |(at, _)| module[at..].to_string())
            }
            _ => continue,
        };
        found.insert(
            rest.clone(),
            Candidate { signature: format!("use {module}"), ..Candidate::word(&rest, Some(Kind::Module)) },
        );
    }
    found.into_values().collect()
}
