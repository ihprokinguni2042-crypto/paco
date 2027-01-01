//! `paco query` and `paco rename`: one question about a program, answered in
//! JSON Lines from the analysis `paco lsp` uses.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::rc::Rc;

use clap::Subcommand;
use paco_span::FileId;
use serde_json::{Map, Value};

use super::analysis::workspace::{FileRange, Program, Workspace, apply};
use super::analysis::{Def, Kind, UseKind, canonical, type_text};
use super::{DriverOutput, is_test_file, json, parent_dir, project_root, stdlib_root};

#[derive(Debug, Subcommand)]
pub enum QueryCommands {
    /// The type of the innermost expression at `<file>:<line>:<column>`.
    Type { position: String },
    /// Where a name is defined.
    Def {
        /// `<file>:<line>:<column>`, or a path such as `geo/shape::area`.
        symbol: String,
    },
    /// Every use of a definition in the project, tests included.
    Refs {
        /// `<file>:<line>:<column>`, or a path such as `geo/shape::area`.
        symbol: String,
    },
    /// The parameters of a function or a method, and what a call does to each.
    Sig {
        /// `<file>:<line>:<column>`, or a path such as `stdlib::string::trim`.
        symbol: String,
    },
    /// The declaration of a definition and its documentation.
    Doc {
        /// `<file>:<line>:<column>`, or a path such as `stdlib::string::trim`.
        symbol: String,
    },
    /// What a file declares.
    Outline { file: PathBuf },
    /// Each `todo()` of a file or a directory, and the type that belongs there.
    Todos {
        #[arg(default_value = ".")]
        path: PathBuf,
    },
}

type Loaded = Rc<Result<Program, String>>;

/// A definition that a symbol names, and the program it was found in.
struct Found {
    program: Loaded,
    def: usize,
    /// The file whose project the question is about.
    from: PathBuf,
}

impl Found {
    fn def(&self) -> Result<&Def, String> {
        Ok(program(&self.program)?.def(self.def))
    }
}

fn program(loaded: &Loaded) -> Result<&Program, String> {
    loaded.as_ref().as_ref().map_err(Clone::clone)
}

pub(crate) fn query(command: &QueryCommands) -> Result<DriverOutput, String> {
    let mut workspace = Workspace::default();
    let (name, answer) = match command {
        QueryCommands::Type { position } => ("type", type_at(&mut workspace, position)?),
        QueryCommands::Def { symbol } => {
            let found = find(&mut workspace, symbol)?;
            ("def", definition(program(&found.program)?, found.def()?))
        }
        QueryCommands::Refs { symbol } => ("refs", references(&mut workspace, symbol)?),
        QueryCommands::Sig { symbol } => ("sig", signature(find(&mut workspace, symbol)?.def()?)?),
        QueryCommands::Doc { symbol } => ("doc", documentation(find(&mut workspace, symbol)?.def()?)),
        QueryCommands::Outline { file } => ("outline", outline(&mut workspace, file)?),
        QueryCommands::Todos { path } => ("todos", todos(&mut workspace, path)?),
    };
    json::result("errors", workspace.error_count());
    push("query", [("query", json!(name))], answer);
    Ok(DriverOutput { stdout: String::new(), stderr: String::new() })
}

pub(crate) fn rename(symbol: &str, new_name: &str, write: bool) -> Result<DriverOutput, String> {
    let mut workspace = Workspace::default();
    let found = find(&mut workspace, symbol)?;
    let def = found.def()?;
    let range = program(&found.program)?.range(def.place);
    let edits = workspace
        .rename(&range, def.kind, new_name)
        .map_err(|reason| format!("`{}` can't be renamed to `{new_name}`: {reason}", def.name))?;
    let mut files: Vec<&PathBuf> = edits.iter().map(|edit| &edit.range.path).collect();
    files.dedup();
    if write {
        // Every text is ready before the first file changes.
        let texts: Vec<String> = files
            .iter()
            .map(|file| apply(&workspace.current_text(file), edits.iter().filter(|edit| edit.range.path == **file)))
            .collect();
        for (file, text) in files.iter().zip(texts) {
            std::fs::write(file, text).map_err(|error| format!("failed to write `{}`: {error}", file.display()))?;
        }
    }
    let listed: Vec<Value> = edits
        .iter()
        .map(|edit| {
            json!({
                "file": shown(&edit.range.path),
                "start": edit.range.start,
                "end": edit.range.end,
                "replacement": edit.replacement,
            })
        })
        .collect();
    json::result("errors", workspace.error_count());
    push("rename", [], json!({"edits": listed, "files": files.len()}));
    Ok(DriverOutput { stdout: String::new(), stderr: String::new() })
}

/// Adds the answer to the output, with its `type` first.
fn push<const N: usize>(kind: &str, first: [(&str, Value); N], answer: Value) {
    let mut object = Map::from_iter([("type".to_string(), json!(kind))]);
    object.extend(first.map(|(name, value)| (name.to_string(), value)));
    if let Value::Object(answer) = answer {
        object.extend(answer);
    }
    json::push(&Value::Object(object));
}

// Symbols.

/// `<file>:<line>:<column>`, if that is what `text` is.
fn position(text: &str) -> Option<(&Path, usize, usize)> {
    let (rest, column) = text.rsplit_once(':')?;
    let (file, line) = rest.rsplit_once(':')?;
    Some((Path::new(file), line.parse().ok()?, column.parse().ok()?))
}

/// The program that has the file of a position, the file and the byte.
fn locate(workspace: &mut Workspace, text: &str) -> Result<(Loaded, FileId, usize), String> {
    let (file, line, column) =
        position(text).ok_or_else(|| format!("`{text}` is not a position: write `<file>:<line>:<column>`"))?;
    let (loaded, id) = file_of(workspace, file)?;
    let source = program(&loaded)?.text(id);
    let start = match line {
        0 => None,
        1 => Some(paco_span::mark_len(source)),
        _ => source.match_indices('\n').nth(line - 2).map(|(at, _)| at + 1),
    };
    let offset = start.and_then(|start| {
        let length = source[start..].find('\n').unwrap_or(source.len() - start);
        (1..=length + 1).contains(&column).then(|| start + column - 1)
    });
    let offset = offset.ok_or_else(|| format!("`{}` has no line {line}, column {column}", file.display()))?;
    Ok((loaded, id, offset))
}

fn file_of(workspace: &mut Workspace, file: &Path) -> Result<(Loaded, FileId), String> {
    if !file.is_file() {
        return Err(format!("there is no file `{}`", file.display()));
    }
    let path = canonical(file);
    let (_, loaded) = workspace.program_of(&path);
    let id = program(&loaded)?.file(&path);
    let id = id.ok_or_else(|| format!("`{}` is not part of a program", file.display()))?;
    Ok((loaded, id))
}

/// The definition of what is at a position, or has a path.
fn find(workspace: &mut Workspace, symbol: &str) -> Result<Found, String> {
    if position(symbol).is_none() {
        return find_path(workspace, symbol);
    }
    let (loaded, file, offset) = locate(workspace, symbol)?;
    let found = {
        let program = program(&loaded)?;
        let uses = program.uses_at(file, offset);
        let on = uses.iter().rev().find(|used| offset < used.place.end).or(uses.last());
        on.map(|used| (used.def, program.files[file.index()].clone()))
    };
    let (def, from) = found.ok_or_else(|| format!("there is no name with a definition at `{symbol}`"))?;
    Ok(Found { program: loaded, def, from })
}

fn find_path(workspace: &mut Workspace, path: &str) -> Result<Found, String> {
    let here = canonical(Path::new(".")).join("main.paco");
    let is_project = project_root(parent_dir(&here)).is_some();
    let mut programs = Vec::new();
    if let Some(rest) = path.strip_prefix("stdlib::") {
        let module = rest.split("::").next().unwrap_or(rest);
        let file = match module {
            "core" => stdlib_root().join("core").join("core.paco"),
            _ => stdlib_root().join(format!("{module}.paco")),
        };
        if !file.is_file() {
            return Err(format!("the standard library has no module `{module}`"));
        }
        programs.push(workspace.program(&canonical(&file)));
    } else if is_project || here.is_file() {
        programs.extend([workspace.program_of(&here).1]);
        programs.extend(workspace.programs_around(&here));
    }
    // What every module sees without a `use`.
    let of_prelude = format!("stdlib::core::{path}");
    let mut alike = Vec::new();
    for loaded in &programs {
        let Ok(program) = loaded.as_ref() else { continue };
        let defs = || program.analysis.index.defs.iter().enumerate().filter(|(_, def)| !is_local(def));
        let named = |wanted: &str| defs().find(|(_, def)| def.path == wanted).map(|(id, _)| id);
        if let Some(def) = named(path).or_else(|| named(&of_prelude)) {
            return Ok(Found { program: loaded.clone(), def, from: here });
        }
        let last = path.rsplit("::").next().unwrap_or(path);
        alike.extend(defs().filter(|(_, def)| def.name == last).map(|(_, def)| format!("`{}`", def.path)));
    }
    if programs.is_empty() {
        return Err(format!("there is no project here to find `{path}` in: give a position, or a path in `stdlib`"));
    }
    let loaded = programs.iter().find(|loaded| loaded.is_ok());
    if let (None, Some(Err(reason))) = (loaded, programs.first().map(AsRef::as_ref)) {
        return Err(reason.clone());
    }
    alike.sort();
    alike.dedup();
    alike.truncate(5);
    let hint = if alike.is_empty() { String::new() } else { format!("; there is {}", alike.join(", ")) };
    Err(format!("nothing here has the path `{path}`{hint}"))
}

fn is_local(def: &Def) -> bool {
    matches!(def.kind, Kind::Local | Kind::Param | Kind::TypeParam)
}

// Answers.

/// A file as the person would name it: from the current directory when it is
/// below it.
pub(crate) fn shown(path: &Path) -> String {
    let here = canonical(Path::new("."));
    let text = path.strip_prefix(here).unwrap_or(path).display().to_string();
    // How Windows writes a canonical path.
    text.strip_prefix(r"\\?\").map(str::to_string).unwrap_or(text)
}

fn location(workspace_text: &str, range: &FileRange) -> Value {
    let point = |at: usize| {
        let before = workspace_text.get(paco_span::mark_len(workspace_text)..at).unwrap_or("");
        let start = before.rfind('\n').map_or(0, |end| end + 1);
        (before.matches('\n').count() + 1, before.len() - start + 1)
    };
    let ((line, column), (end_line, end_column)) = (point(range.start), point(range.end));
    json!({
        "file": shown(&range.path),
        "line": line,
        "column": column,
        "end_line": end_line,
        "end_column": end_column,
        "start": range.start,
        "end": range.end,
    })
}

fn location_in(program: &Program, place: super::analysis::Place) -> Value {
    location(program.text(place.file), &program.range(place))
}

fn kind_name(kind: Kind) -> &'static str {
    match kind {
        Kind::Module => "module",
        Kind::Function => "fn",
        Kind::Method => "method",
        Kind::Struct => "struct",
        Kind::Enum => "enum",
        Kind::Trait => "trait",
        Kind::Field => "field",
        Kind::Variant => "variant",
        Kind::Const => "const",
        Kind::TypeParam => "type_param",
        Kind::AssocType => "assoc_type",
        Kind::Param => "param",
        Kind::Local => "local",
    }
}

fn type_at(workspace: &mut Workspace, position: &str) -> Result<Value, String> {
    let (loaded, file, offset) = locate(workspace, position)?;
    let program = program(&loaded)?;
    // The name a `let` or a parameter gives is no expression, but has a type.
    let mut uses = program.uses_at(file, offset).into_iter();
    let declared = uses.find(|used| used.kind == UseKind::Declaration && offset < used.place.end);
    let declared = declared.and_then(|used| Some((used.place, program.def(used.def).ty.as_ref()?)));
    let index = &program.analysis.index;
    let on = index.types.iter().filter(|(place, _)| place.touches(file, offset) && offset < place.end);
    let on = on.min_by_key(|(place, _)| place.end - place.start).or_else(|| index.type_at(file, offset));
    let (place, ty) = declared
        .or(on.map(|(place, ty)| (*place, ty)))
        .ok_or_else(|| format!("there is no expression with a type at `{position}`"))?;
    Ok(json!({"expr": location_in(program, place), "ty": type_text(ty)}))
}

fn definition(program: &Program, def: &Def) -> Value {
    json!({"kind": kind_name(def.kind), "path": def.path, "location": location_in(program, def.place)})
}

fn references(workspace: &mut Workspace, symbol: &str) -> Result<Value, String> {
    let found = find(workspace, symbol)?;
    let program = program(&found.program)?;
    let def = program.def(found.def);
    let uses = workspace.references(&program.range(def.place), &found.from);
    let uses = uses.iter().filter_map(|used| {
        let kind = match used.kind {
            UseKind::Declaration => return None,
            UseKind::Call => "call",
            UseKind::Read => "read",
            UseKind::Write => "write",
            UseKind::Type => "type",
            UseKind::Pattern => "pattern",
        };
        let place = location(&workspace.current_text(&used.range.path), &used.range);
        Some(json!({"location": place, "in_test": is_test_file(&used.range.path), "kind": kind}))
    });
    let uses: Vec<Value> = uses.collect();
    Ok(json!({"def": definition(program, def), "refs": uses}))
}

fn signature(def: &Def) -> Result<Value, String> {
    let Some(function) = &def.function else {
        let kind = kind_name(def.kind);
        return Err(format!("`{}` is a {kind}, not a function: `paco query doc` has its declaration", def.path));
    };
    let generics = function.generics.iter().map(|(name, bounds)| json!({"name": name, "bounds": bounds}));
    let params = function.params.iter();
    let params = params.map(|param| json!({"name": param.name, "ty": param.ty, "mode": param.mode}));
    Ok(json!({
        "path": def.path,
        "generics": generics.collect::<Vec<_>>(),
        "params": params.collect::<Vec<_>>(),
        "returns": function.returns,
        "pub": def.is_pub,
        "doc": def.doc,
    }))
}

fn documentation(def: &Def) -> Value {
    json!({"path": def.path, "signature": def.signature, "doc": def.doc, "examples": examples(&def.doc)})
}

/// The code between the ``` lines of `doc`.
fn examples(doc: &str) -> Vec<String> {
    let mut found = Vec::new();
    let mut open: Option<Vec<&str>> = None;
    for line in doc.lines() {
        match (line.trim_start().starts_with("```"), open.take()) {
            (true, Some(lines)) => found.push(lines.join("\n")),
            (true, None) => open = Some(Vec::new()),
            (false, Some(mut lines)) => {
                lines.push(line);
                open = Some(lines);
            }
            (false, None) => {}
        }
    }
    found
}

fn todos(workspace: &mut Workspace, path: &Path) -> Result<Value, String> {
    let programs =
        if path.is_dir() { workspace.programs_in(&canonical(path)) } else { vec![file_of(workspace, path)?.0] };
    let asked = canonical(path);
    let mut found = BTreeMap::new();
    for program in programs.iter().filter_map(|loaded| loaded.as_ref().as_ref().ok()) {
        for todo in program.analysis.diagnostics.iter().filter(|found| found.code() == "PACO-L0004") {
            let place = program.span(todo.primary().span);
            let range = program.range(place);
            if !range.path.starts_with(&asked) {
                continue;
            }
            let functions = program.analysis.index.defs.iter().filter(|def| def.function.is_some());
            let around = functions.filter(|def| def.whole.touches(place.file, place.start));
            let function = around.min_by_key(|def| def.whole.end - def.whole.start).map(|def| &def.path);
            let answer = json!({
                "location": location_in(program, place),
                "message": todo.field("todo_message"),
                "expected_type": todo.field("expected_type"),
                "function": function,
            });
            found.insert(range, answer);
        }
    }
    Ok(json!({"todos": found.into_values().collect::<Vec<_>>()}))
}

fn outline(workspace: &mut Workspace, file: &Path) -> Result<Value, String> {
    let (loaded, id) = file_of(workspace, file)?;
    let program = program(&loaded)?;
    let item = |def: &Def, parts: Vec<Value>| {
        json!({
            "kind": kind_name(def.kind),
            "name": def.name,
            "pub": def.is_pub,
            "location": location_in(program, def.place),
            "signature": def.signature.lines().next().unwrap_or("").trim_end_matches(" {"),
            "children": parts,
        })
    };
    let index = &program.analysis.index;
    let items = index.outline(id).into_iter();
    let items: Vec<Value> =
        items.map(|(def, parts)| item(def, parts.into_iter().map(|part| item(part, Vec::new())).collect())).collect();
    let module = index.modules.iter().find(|module| module.files.contains(&id)).and_then(|module| module.def);
    Ok(json!({"module": module.map(|module| &index.defs[module].path), "items": items}))
}
