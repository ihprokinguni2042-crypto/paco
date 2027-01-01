//! `paco fix`, and what every fix needs the whole program for: whether it can be
//! made unread, and what a function that is not there yet takes and returns.

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;

use paco_diag::{Applicability, Diagnostic, Edit, Fix, Reporter, Severity};
use paco_span::{FileId, SourceMap, Span};
use paco_syntax::lex::{Token, TokenKind, lex};
use paco_types::Type;

use crate::analysis::workspace::{FileEdit, FileRange, Workspace, apply};
use crate::analysis::{Analysis, Extent, Kind, OpenFiles, Place, analyze_in, canonical, is_running, type_text};
use crate::{DriverOutput, bodies, json, project_root};

/// How many fixes are checked one by one when they don't fit together. The
/// ones after them are left for a person to read.
const MAX_ALONE: usize = 16;

/// A round makes every fix that can be made at once. What it leaves apart, or
/// what shows only after it, is for the next.
const MAX_ROUNDS: usize = 10;

/// `paco fix`: makes the mechanical fixes of the programs that `path` has files
/// of, in the files under it.
pub(crate) fn run(path: &Path, dry_run: bool) -> Result<DriverOutput, String> {
    if !path.exists() {
        return Err(format!("`{}` does not exist", path.display()));
    }
    if path.is_file() && path.extension().is_none_or(|extension| extension != "paco") {
        let path = path.display();
        return Err(format!("`{path}` is not a `.paco` file; `paco mod migrate` rewrites the imports of a `paco.mod`"));
    }
    let asked = canonical(path);
    let mut workspace = Workspace::default();
    let mut changed = Changed::default();
    let mut lines = String::new();
    for _ in 0..MAX_ROUNDS {
        let (edits, fixed) = round(&mut workspace, &asked, &changed)?;
        if edits.is_empty() {
            break;
        }
        lines.push_str(&fixed);
        let files: BTreeSet<PathBuf> = edits.iter().map(|edit| edit.range.path.clone()).collect();
        for file in files {
            let own: Vec<FileEdit> = edits.iter().filter(|edit| edit.range.path == file).cloned().collect();
            let before = workspace.current_text(&file);
            workspace.set_text(&file, Some(apply(&before, own.iter())));
            changed.entry(file).or_insert_with(|| (before, Vec::new())).1.push(own);
        }
    }
    programs(&mut workspace, &asked)?;
    let errors = workspace.error_count();
    if !dry_run {
        for file in changed.keys() {
            std::fs::write(file, workspace.current_text(file))
                .map_err(|error| format!("failed to write `{}`: {error}", file.display()))?;
        }
    }
    json::result("errors", errors);
    match errors {
        0 => Ok(DriverOutput { stdout: lines, stderr: String::new() }),
        _ if json::active() => Err(String::new()),
        1 => Err(format!("{lines}1 error left: `paco check` shows it")),
        _ => Err(format!("{lines}{errors} errors left: `paco check` shows them")),
    }
}

/// The text each changed file had at first, and the edits of each round.
type Changed = BTreeMap<PathBuf, (String, Vec<Vec<FileEdit>>)>;

/// The line and column that `at`, an offset in the text of now, had before the
/// first round.
fn line_and_column(workspace: &Workspace, changed: &Changed, file: &Path, mut at: usize) -> (usize, usize) {
    let now;
    let text = match changed.get(file) {
        Some((text, rounds)) => {
            for edits in rounds.iter().rev() {
                at = before(edits, file, at).unwrap_or(at);
            }
            text
        }
        None => {
            now = workspace.current_text(file);
            &now
        }
    };
    let above = text.get(paco_span::mark_len(text)..at.min(text.len())).unwrap_or("");
    (above.matches('\n').count() + 1, above.len() - above.rfind('\n').map_or(0, |line| line + 1) + 1)
}

type Programs = Vec<Rc<Result<crate::analysis::workspace::Program, String>>>;

fn programs(workspace: &mut Workspace, asked: &Path) -> Result<Programs, String> {
    let programs = if asked.is_dir() { workspace.programs_in(asked) } else { vec![workspace.program_of(asked).1] };
    match programs.iter().find_map(|program| program.as_ref().as_ref().err()) {
        Some(reason) => Err(reason.clone()),
        None => Ok(programs),
    }
}

/// The edits that can be made now, and a line about each fix they are.
fn round(workspace: &mut Workspace, asked: &Path, changed: &Changed) -> Result<(Vec<FileEdit>, String), String> {
    let mut edits: Vec<FileEdit> = Vec::new();
    let mut lines = String::new();
    // Another project below has its own `paco.mod`, and a library isn't ours.
    let root = project_root(if asked.is_dir() { asked } else { crate::parent_dir(asked) });
    let is_ours = |edit: &FileEdit| {
        edit.range.path.starts_with(asked) && project_root(crate::parent_dir(&edit.range.path)) == root
    };
    for program in programs(workspace, asked)? {
        let Ok(program) = program.as_ref() else { continue };
        let mut found = program.analysis.diagnostics.clone();
        let sources = &program.analysis.sources;
        let checked = Program { entry: &program.files[0], open: workspace.open(), sources };
        let fits_together = checked.settle(&mut found);
        for found in &found {
            let Some(fix) = found.fixes().first().filter(|fix| fix.applicability == Applicability::Mechanical) else {
                continue;
            };
            let own = checked.file_edits(&fix.edits);
            if !own.iter().all(is_ours) || !fit(&own, &edits) || own.iter().all(|edit| edits.contains(edit)) {
                continue;
            }
            let (code, title) = (found.code(), &fix.title);
            let place = checked.place(found.primary().span);
            let path = &program.files[place.file.index()];
            let (line, column) = line_and_column(workspace, changed, path, place.start);
            let file = crate::query::shown(path);
            lines.push_str(&format!("fixed {code} {file}:{line}:{column}: {title}\n"));
            json::push(&serde_json::json!({
                "type": "fixed", "file": file, "line": line, "column": column, "code": code, "title": title,
            }));
            edits.extend(own);
            if !fits_together {
                break;
            }
        }
    }
    Ok((without_repeats(edits.into_iter()), lines))
}

/// The diagnostics to print, `None` when they are ready as they are.
pub(crate) fn settled(reporter: &Reporter, sources: &SourceMap) -> Option<Reporter> {
    let is_open = |found: &Diagnostic| {
        found.code() == NOT_FOUND || found.fixes().iter().any(|fix| fix.applicability != Applicability::Review)
    };
    if is_running() || !reporter.diagnostics().iter().any(is_open) {
        return None;
    }
    let entry = PathBuf::from(sources.file_name(FileId::ROOT)?);
    // The text that was checked, which may be in no file.
    let text = sources.source(FileId::ROOT)?.to_string();
    let open: OpenFiles = Rc::new([(canonical(&entry), text)].into());
    let mut settled = reporter.clone();
    bodies::aside(|| Program { entry: &entry, open: &open, sources }.settle(settled.diagnostics_mut()));
    Some(settled)
}

/// The name of a function that isn't there, or of anything else.
const NOT_FOUND: &str = "PACO-E0201";

/// A program with diagnostics.
pub(crate) struct Program<'a> {
    pub(crate) entry: &'a Path,
    pub(crate) open: &'a OpenFiles,
    pub(crate) sources: &'a SourceMap,
}

/// A fix that says it is mechanical.
struct Claim {
    /// Where the diagnostic is, and which one of its fixes this is.
    found: usize,
    fix: usize,
    is_error: bool,
    edits: Vec<FileEdit>,
    /// The places the diagnostic and the edits are at.
    around: Vec<(PathBuf, usize)>,
}

/// How often each error is there.
struct Errors {
    counts: BTreeMap<(String, String), usize>,
    stopped: bool,
}

impl Program<'_> {
    /// Completes the fixes of `found`. Gives whether all the mechanical ones
    /// can be made at once.
    pub(crate) fn settle(&self, found: &mut [Diagnostic]) -> bool {
        self.lay_out(found);
        self.create_functions(found);
        self.confirm(found)
    }

    /// Indents the lines a fix adds like the one it starts in.
    fn lay_out(&self, found: &mut [Diagnostic]) {
        let edits = found.iter_mut().flat_map(|found| found.fixes_mut()).flat_map(|fix| &mut fix.edits);
        for edit in edits.filter(|edit| edit.replacement.contains('\n')) {
            let at = self.place(edit.span);
            let Some(before) = self.sources.source(at.file).and_then(|text| text.get(..at.start)) else { continue };
            let line = before.rsplit('\n').next().unwrap_or_default();
            let indent: String = line.chars().take_while(|char| matches!(char, ' ' | '\t')).collect();
            edit.replacement = edit.replacement.replace('\n', &format!("\n{indent}"));
        }
    }

    fn place(&self, span: Span) -> Place {
        let span = self.sources.in_file(span).unwrap_or(span);
        Place { file: span.file_id(), start: span.start(), end: span.end() }
    }

    fn path(&self, file: FileId) -> PathBuf {
        canonical(Path::new(self.sources.file_name(file).unwrap_or_default()))
    }

    pub(crate) fn file_edits(&self, edits: &[Edit]) -> Vec<FileEdit> {
        let edit = |edit: &Edit| {
            let at = self.place(edit.span);
            let range = FileRange { path: self.path(at.file), start: at.start, end: at.end };
            FileEdit { range, replacement: edit.replacement.clone() }
        };
        edits.iter().map(edit).collect()
    }

    /// The text of `path` in the program.
    fn text(&self, path: &Path) -> String {
        crate::analysis::read_open(self.open, path).unwrap_or_default()
    }

    /// The analysis of the program with `edits` made.
    fn edited(&self, edits: &[FileEdit], around: &[(PathBuf, usize)]) -> Option<Analysis> {
        let mut open = self.open.clone();
        let paths: HashSet<&PathBuf> = edits.iter().map(|edit| &edit.range.path).collect();
        for path in paths {
            let text = apply(&self.text(path), edits.iter().filter(|edit| edit.range.path == *path));
            Rc::make_mut(&mut open).insert(path.clone(), text);
        }
        let around: Vec<_> = around.iter().map(|(path, at)| (path.clone(), moved(edits, path, *at))).collect();
        analyze_in(self.entry, &open, Extent::Around(&around)).ok()
    }

    // Fixes that can be made unread.

    /// Leaves as mechanical only the fixes after which the compiler has nothing
    /// new to say about the functions they are in.
    fn confirm(&self, found: &mut [Diagnostic]) -> bool {
        let claims: Vec<Claim> = (0..).zip(&*found).flat_map(|(at, found)| self.claims(at, found)).collect();
        if claims.is_empty() {
            return true;
        }
        let around: Vec<_> = claims.iter().flat_map(|claim| claim.around.clone()).collect();
        let before = if claims.iter().any(|claim| claim.is_error) {
            self.edited(&[], &around).map(|analysis| errors(&analysis))
        } else {
            Some(Errors { counts: BTreeMap::new(), stopped: false })
        };
        let mut together: Vec<&Claim> = Vec::new();
        for claim in &claims {
            if together.iter().all(|other| fit(&claim.edits, &other.edits)) {
                together.push(claim);
            }
        }
        let fits = before.as_ref().is_some_and(|before| self.works(&together, before));
        let mut confirmed = HashSet::new();
        if fits {
            confirmed.extend(together.iter().map(|claim| (claim.found, claim.fix)));
        }
        let left = claims.iter().filter(|claim| !confirmed.contains(&(claim.found, claim.fix)));
        let alone: Vec<_> = left
            .take(if claims.len() == 1 { 0 } else { MAX_ALONE })
            .filter(|claim| before.as_ref().is_some_and(|before| self.works(&[claim], before)))
            .map(|claim| (claim.found, claim.fix))
            .collect();
        let is_together = alone.is_empty();
        confirmed.extend(alone);
        for claim in claims.iter().filter(|claim| !confirmed.contains(&(claim.found, claim.fix))) {
            found[claim.found].fixes_mut()[claim.fix].applicability = Applicability::Review;
        }
        found.iter_mut().for_each(Diagnostic::sort_fixes);
        is_together
    }

    fn claims(&self, at: usize, found: &Diagnostic) -> impl Iterator<Item = Claim> {
        let place = self.place(found.primary().span);
        let own = (self.path(place.file), place.start);
        let is_error = found.severity() == Severity::Error;
        let fixes = found.fixes().iter().enumerate();
        let fixes = fixes.filter(|(_, fix)| fix.applicability == Applicability::Mechanical);
        fixes.map(move |(fix, Fix { edits, .. })| {
            let edits = self.file_edits(edits);
            let places = edits.iter().map(|edit| (edit.range.path.clone(), edit.range.start));
            Claim { found: at, fix, is_error, around: std::iter::once(own.clone()).chain(places).collect(), edits }
        })
    }

    /// Whether the errors of `claims` go away with their edits, and no other
    /// one comes.
    fn works(&self, claims: &[&Claim], before: &Errors) -> bool {
        let edits = without_repeats(claims.iter().flat_map(|claim| claim.edits.iter().cloned()));
        let around: Vec<_> = claims.iter().flat_map(|claim| claim.around.clone()).collect();
        let Some(analysis) = self.edited(&edits, &around) else { return false };
        let files: HashSet<PathBuf> = (0..)
            .map_while(|file| analysis.sources.file_name(FileId::new(file)))
            .map(|name| canonical(Path::new(name)))
            .collect();
        if edits.iter().any(|edit| !files.contains(&edit.range.path)) {
            return false;
        }
        let after = errors(&analysis);
        if before.stopped && !after.stopped {
            // The later passes had not said anything yet.
            return true;
        }
        let is_known = |(error, count): (&(String, String), &usize)| before.counts.get(error) >= Some(count);
        let fixed = claims.iter().filter(|claim| claim.is_error).count();
        let count = |errors: &Errors| errors.counts.values().sum::<usize>();
        after.counts.iter().all(is_known) && count(&after) + fixed <= count(before)
    }

    // Functions that aren't there.

    /// Gives each call of a function that isn't there the fix that writes it,
    /// with the types that the call has.
    fn create_functions(&self, found: &mut [Diagnostic]) {
        let unknown: Vec<(usize, Unknown)> = (0..)
            .zip(&*found)
            .filter(|(_, found)| found.code() == NOT_FOUND && found.fixes().is_empty())
            .filter_map(|(at, found)| Some((at, self.unknown(self.place(found.primary().span))?)))
            .collect();
        if unknown.iter().all(|(_, unknown)| unknown.call.is_none()) {
            return;
        }
        // Each name becomes a `todo()` which says what it is expected to be. A
        // call keeps its arguments, for their types.
        let edits: Vec<FileEdit> = unknown.iter().flat_map(|(_, unknown)| unknown.as_todo()).collect();
        let around: Vec<_> = unknown.iter().map(|(_, unknown)| (unknown.path.clone(), unknown.place.start)).collect();
        let Some(analysis) = self.edited(&edits, &around) else { return };
        for (at, unknown) in &unknown {
            if let Some(fix) = self.new_function(unknown, &edits, &analysis) {
                found[*at].add_fix(fix);
            }
        }
    }

    fn unknown(&self, place: Place) -> Option<Unknown> {
        let source = self.sources.source(place.file)?;
        let name = source.get(place.start..place.end)?.to_string();
        let path = self.path(place.file);
        let tokens = lex(source, place.file, &mut Reporter::new());
        let at = tokens.iter().position(|token| token.span.start() == place.start)?;
        let call = Call::read(&tokens[at + 1..]).filter(|_| name.starts_with(|first: char| first.is_ascii_lowercase()));
        Some(Unknown { path, place, name, call })
    }

    fn new_function(&self, unknown: &Unknown, edits: &[FileEdit], analysis: &Analysis) -> Option<Fix> {
        let call = unknown.call.as_ref()?;
        let files = (0..).map_while(|file| analysis.sources.file_name(FileId::new(file)).map(|name| (file, name)));
        let file = files.filter(|(_, name)| canonical(Path::new(name)) == unknown.path).last()?.0;
        let now = |offset: usize| moved(edits, &unknown.path, offset);
        let in_file = |span: Span| analysis.sources.in_file(span).unwrap_or(span);

        let mut params: Vec<String> = Vec::new();
        let mut names: Vec<String> = Vec::new();
        for arg in &call.args {
            let is_arg = |place: &Place| {
                (place.file, place.start, place.end) == (FileId::new(file), now(arg.start), now(arg.end - 1) + 1)
            };
            let ty = &analysis.index.types.iter().find(|(place, _)| is_arg(place))?.1;
            let base = arg.name.clone().unwrap_or_else(|| "value".to_string());
            let taken = |name: &String| names.contains(name);
            let name =
                std::iter::once(base.clone()).chain((2..).map(|n| format!("{base}{n}"))).find(|it| !taken(it))?;
            params.push(format!("{name}: {}", written(ty, analysis)?));
            names.push(name);
        }
        let start = now(call.close) + call.todo_at();
        let todo = analysis.diagnostics.iter().find(|found| {
            let span = in_file(found.primary().span);
            found.code() == "PACO-L0004" && span.file_id() == FileId::new(file) && span.start() == start
        })?;
        let returns = match todo.field("expected_type") {
            None | Some("()") => String::new(),
            Some(ty) => format!(" -> {ty}"),
        };
        let name = &unknown.name;
        let text = format!("fn {name}({}){returns} {{\n    todo()\n}}", params.join(", "));
        // After the item with the call, or at the end when it is in a block
        // that has no name.
        let source = self.sources.source(unknown.place.file)?;
        let index = &analysis.index;
        let at = now(unknown.place.start);
        let around = index.defs.iter().filter(|def| def.owner.is_none() && def.scope.is_none());
        let around = around.filter(|def| def.whole.touches(FileId::new(file), at) && def.whole.end < usize::MAX);
        let kinds = [Kind::Function, Kind::Struct, Kind::Enum];
        let item = around.filter(|def| kinds.contains(&def.kind)).max_by_key(|def| def.whole.end - def.whole.start);
        let (at, text) = match item.and_then(|item| before(edits, &unknown.path, item.whole.end)) {
            Some(end) => (end, format!("\n\n{text}")),
            None => (source.len(), format!("{}\n{text}\n", if source.ends_with('\n') { "" } else { "\n" })),
        };
        let edit = Edit::new(Span::new(unknown.place.file, at, at), text);
        Some(Fix {
            title: format!("create the function `{name}`"),
            edits: vec![edit],
            applicability: Applicability::Placeholder,
        })
    }
}

/// A name that nothing declares.
struct Unknown {
    path: PathBuf,
    place: Place,
    name: String,
    call: Option<Call>,
}

/// The arguments of a call, in bytes of its file.
struct Call {
    args: Vec<Arg>,
    ends_in_comma: bool,
    /// Where its `)` is.
    close: usize,
    /// Right after its `(`.
    open: usize,
}

struct Arg {
    start: usize,
    end: usize,
    /// The variable or field it is.
    name: Option<String>,
}

impl Call {
    /// Reads `(a, b)` from the tokens after the name that is called.
    fn read(tokens: &[Token]) -> Option<Self> {
        if tokens.first()?.kind != TokenKind::LeftParen {
            return None;
        }
        let (mut depth, mut start, mut args) = (0usize, 1, Vec::new());
        for (at, token) in tokens.iter().enumerate() {
            match token.kind {
                TokenKind::LeftParen | TokenKind::LeftBracket | TokenKind::LeftBrace => depth += 1,
                TokenKind::RightParen | TokenKind::RightBracket | TokenKind::RightBrace => depth -= 1,
                // A named argument says a name that the type of the call doesn't have.
                TokenKind::Colon if depth == 1 => return None,
                _ => {}
            }
            let ends = depth == 0;
            if ends || depth == 1 && token.kind == TokenKind::Comma {
                if let [first, .., last] | [first @ last] = &tokens[start..at] {
                    let name = (last.kind == TokenKind::Identifier).then(|| last.lexeme.clone());
                    args.push(Arg { start: first.span.start(), end: last.span.end(), name });
                }
                start = at + 1;
            }
            if ends {
                let ends_in_comma = tokens[at - 1].kind == TokenKind::Comma;
                return Some(Self { args, ends_in_comma, close: token.span.start(), open: tokens[0].span.end() });
            }
        }
        None
    }

    /// What takes the place of the `)`.
    fn tail(&self) -> &'static str {
        match (self.args.is_empty(), self.ends_in_comma) {
            (true, _) => "0, 0); todo() })",
            (_, true) => " 0); todo() })",
            _ => ", 0); todo() })",
        }
    }

    /// Where in [`Self::tail`] the `todo()` is.
    fn todo_at(&self) -> usize {
        self.tail().find("todo").unwrap_or(0)
    }
}

impl Unknown {
    fn as_todo(&self) -> Vec<FileEdit> {
        let edit = |start: usize, end: usize, text: &str| FileEdit {
            range: FileRange { path: self.path.clone(), start, end },
            replacement: text.to_string(),
        };
        match &self.call {
            Some(call) => {
                vec![edit(self.place.start, call.open, "({ let _ = ("), edit(call.close, call.close + 1, call.tail())]
            }
            None => vec![edit(self.place.start, self.place.end, "todo()")],
        }
    }
}

/// `ty` as the parameter of a new function has it, `None` when that takes more
/// than its name.
fn written(ty: &Type, analysis: &Analysis) -> Option<String> {
    let text = type_text(ty);
    let is_plain = |char: char| char.is_alphanumeric() || "_:<>[](),;& .".contains(char);
    let words = text.split(|char: char| !char.is_alphanumeric() && char != '_');
    let has_name = |ty: &Type| !matches!(ty, Type::Unknown | Type::Error | Type::Never | Type::Unit | Type::Fn(..));
    let is_param = |word: &str| analysis.index.defs.iter().any(|def| def.kind == Kind::TypeParam && def.name == word);
    let mut unnamed = words.filter(|word| matches!(*word, "unknown" | "error" | "never" | "fn") || is_param(word));
    (has_name(ty) && text.chars().all(is_plain) && unnamed.next().is_none()).then_some(text)
}

fn errors(analysis: &Analysis) -> Errors {
    let mut counts = BTreeMap::new();
    for found in analysis.diagnostics.iter().filter(|found| found.severity() == Severity::Error) {
        *counts.entry((found.code().to_string(), found.primary().message.clone())).or_default() += 1;
    }
    Errors { counts, stopped: analysis.stopped }
}

/// Where the byte `offset` of `path` is after `edits`.
fn moved(edits: &[FileEdit], path: &Path, offset: usize) -> usize {
    let earlier = edits.iter().filter(|edit| edit.range.path == path && edit.range.end <= offset);
    let (added, removed) = earlier.fold((0, 0), |(added, removed), edit| {
        (added + edit.replacement.len(), removed + edit.range.end - edit.range.start)
    });
    offset + added - removed
}

/// Where the byte that is at `offset` after `edits` was.
fn before(edits: &[FileEdit], path: &Path, offset: usize) -> Option<usize> {
    let mut own: Vec<_> = edits.iter().filter(|edit| edit.range.path == path).collect();
    own.sort_by_key(|edit| edit.range.start);
    own.into_iter().try_fold(offset, |offset, edit| {
        if offset <= edit.range.start {
            return Some(offset);
        }
        (offset + edit.range.end - edit.range.start).checked_sub(edit.replacement.len())
    })
}

/// Whether two groups of edits can both be made: they are apart, or the same.
fn fit(one: &[FileEdit], other: &[FileEdit]) -> bool {
    let apart = |a: &FileEdit, b: &FileEdit| {
        a.range.path != b.range.path || a.range.end < b.range.start || b.range.end < a.range.start || a == b
    };
    one.iter().all(|a| other.iter().all(|b| apart(a, b)))
}

pub(crate) fn without_repeats(edits: impl Iterator<Item = FileEdit>) -> Vec<FileEdit> {
    let mut found: Vec<FileEdit> = Vec::new();
    for edit in edits {
        if !found.contains(&edit) {
            found.push(edit);
        }
    }
    found
}
