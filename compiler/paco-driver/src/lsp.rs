//! `paco lsp`: the Language Server Protocol over stdin and stdout.
//!
//! It adds no analysis. Each request is a question to `analysis`, so an editor
//! never gets another answer than `paco check` and the rest of the commands.
//! It never writes a file: a change is returned as edits.

mod position;
mod rpc;

use std::collections::{HashMap, HashSet, VecDeque};
use std::io::{Read, Write};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};
use std::sync::mpsc::{Receiver, RecvTimeoutError, channel};
use std::time::{Duration, Instant};

use paco_diag::{Applicability, Diagnostic, Severity};
use paco_span::{FileId, Span};
use serde_json::{Value, json};

use crate::analysis::complete::complete;
use crate::analysis::workspace::{FileEdit, FileRange, Program, Workspace};
use crate::analysis::{Def, Kind, UseKind, canonical, type_text};
use crate::fixes;
use position::Encoding;

/// How long without typing before the diagnostics are computed again.
const PAUSE: Duration = Duration::from_millis(150);

const INVALID_PARAMS: i64 = -32602;
const METHOD_NOT_FOUND: i64 = -32601;
const INTERNAL_ERROR: i64 = -32603;
const NOT_INITIALIZED: i64 = -32002;
const REQUEST_FAILED: i64 = -32803;
const REQUEST_CANCELLED: i64 = -32800;

/// A request that can't be answered: its code and the reason.
type Failure = (i64, String);

struct Server<W> {
    output: W,
    encoding: Encoding,
    /// Each open document's address as the client writes it.
    open: HashMap<PathBuf, String>,
    workspace: Workspace,
    /// The files that show diagnostics now.
    published: HashSet<PathBuf>,
    /// The documentation of what the last completion offered.
    offered_docs: Vec<String>,
    /// When to compute the diagnostics again.
    due: Option<Instant>,
    initialized: bool,
    shut_down: bool,
}

/// Serves one client until it says `exit` or closes the input. Returns the
/// exit status: 0 only after a `shutdown` request.
pub(crate) fn serve(input: impl Read + Send + 'static, output: impl Write) -> i32 {
    let (sender, incoming) = channel();
    std::thread::spawn(move || {
        let mut input = std::io::BufReader::new(input);
        while let Some(message) = rpc::read(&mut input) {
            if sender.send(message).is_err() {
                return;
            }
        }
    });
    Server {
        output,
        encoding: Encoding::Utf16,
        open: HashMap::new(),
        workspace: Workspace::default(),
        published: HashSet::new(),
        offered_docs: Vec::new(),
        due: None,
        initialized: false,
        shut_down: false,
    }
    .run(&incoming)
}

impl<W: Write> Server<W> {
    fn run(&mut self, incoming: &Receiver<Value>) -> i32 {
        let mut waiting = VecDeque::new();
        loop {
            waiting.extend(incoming.try_iter());
            let Some(message) = waiting.pop_front() else {
                let next = match self.due {
                    Some(due) => incoming.recv_timeout(due.saturating_duration_since(Instant::now())),
                    None => incoming.recv().map_err(|_| RecvTimeoutError::Disconnected),
                };
                match next {
                    Ok(message) => waiting.push_back(message),
                    Err(RecvTimeoutError::Timeout) => {
                        self.due = None;
                        self.publish_diagnostics(incoming, &mut waiting);
                    }
                    Err(RecvTimeoutError::Disconnected) => return i32::from(!self.shut_down),
                }
                continue;
            };
            let method = message["method"].as_str().unwrap_or("");
            if method == "exit" {
                return i32::from(!self.shut_down);
            }
            let Some(id) = message.get("id").filter(|_| !method.is_empty()) else {
                self.notification(method, &message["params"]);
                continue;
            };
            let cancelled =
                waiting.iter().any(|later| later["method"] == "$/cancelRequest" && later["params"]["id"] == *id);
            let answer = if cancelled {
                Err((REQUEST_CANCELLED, "cancelled".to_string()))
            } else {
                self.request_or_failure(method, &message["params"])
            };
            self.respond(id, answer);
        }
    }

    fn send(&mut self, message: &Value) {
        // A client that is gone also closes the input, which ends the server.
        let _ = rpc::write(&mut self.output, message);
    }

    fn respond(&mut self, id: &Value, answer: Result<Value, Failure>) {
        self.send(&match answer {
            Ok(result) => json!({"jsonrpc": "2.0", "id": id, "result": result}),
            Err((code, message)) => {
                json!({"jsonrpc": "2.0", "id": id, "error": {"code": code, "message": message}})
            }
        });
    }

    /// A panic of the compiler answers this request with an error, and the
    /// next one starts from a new analysis.
    fn request_or_failure(&mut self, method: &str, params: &Value) -> Result<Value, Failure> {
        catch_unwind(AssertUnwindSafe(|| self.request(method, params))).unwrap_or_else(|_| {
            self.workspace.forget_programs();
            Err((INTERNAL_ERROR, format!("internal compiler error in `{method}`")))
        })
    }

    fn request(&mut self, method: &str, params: &Value) -> Result<Value, Failure> {
        if method == "initialize" {
            return Ok(self.initialize(params));
        }
        if !self.initialized {
            return Err((NOT_INITIALIZED, "the first request must be `initialize`".to_string()));
        }
        match method {
            "shutdown" => {
                self.shut_down = true;
                Ok(Value::Null)
            }
            "textDocument/hover" => {
                self.at_position(params, |server, program, file, offset| Ok(server.hover(program, file, offset)))
            }
            "textDocument/definition" => self.at_position(params, |server, program, file, offset| {
                let uses = program.uses_at(file, offset);
                let places = uses.iter().map(|used| program.range(program.def(used.def).place));
                Ok(places.filter_map(|range| server.location(program, &range)).collect())
            }),
            "textDocument/completion" => self.completion(params),
            "completionItem/resolve" => Ok(self.resolved(params)),
            "textDocument/references" => self.references(params),
            "textDocument/documentHighlight" => {
                self.at_position(params, |server, program, file, offset| Ok(server.highlights(program, file, offset)))
            }
            "textDocument/prepareRename" => self.at_position(params, |server, program, file, offset| {
                let uses = program.uses_at(file, offset);
                let used = uses.last().filter(|used| program.def(used.def).kind != Kind::Module);
                Ok(used.map_or(Value::Null, |used| {
                    server.range(&program.files[file.index()], program.text(file), used.place.start, used.place.end)
                }))
            }),
            "textDocument/rename" => self.rename(params),
            "textDocument/documentSymbol" => {
                self.in_document(params, |server, program, file| Ok(server.symbols(program, file)))
            }
            "textDocument/formatting" => self.formatting(params),
            "textDocument/codeAction" => self.code_actions(params),
            _ => Err((METHOD_NOT_FOUND, format!("`{method}` is not supported"))),
        }
    }

    fn initialize(&mut self, params: &Value) -> Value {
        self.initialized = true;
        let offered = params["capabilities"]["general"]["positionEncodings"].as_array();
        if offered.is_some_and(|offered| offered.iter().any(|encoding| encoding == "utf-8")) {
            self.encoding = Encoding::Utf8;
        }
        json!({
            "capabilities": {
                "positionEncoding": self.encoding.name(),
                "textDocumentSync": {"openClose": true, "change": 1, "save": true},
                "completionProvider": {"triggerCharacters": [".", ":", "/"], "resolveProvider": true},
                "hoverProvider": true,
                "definitionProvider": true,
                "referencesProvider": true,
                "documentHighlightProvider": true,
                "documentSymbolProvider": true,
                "documentFormattingProvider": true,
                "renameProvider": {"prepareProvider": true},
                "codeActionProvider": {"codeActionKinds": ["quickfix"]},
            },
            "serverInfo": {"name": "paco", "version": env!("CARGO_PKG_VERSION")},
        })
    }

    fn notification(&mut self, method: &str, params: &Value) {
        let document = &params["textDocument"];
        let text = match method {
            "textDocument/didOpen" => document["text"].as_str(),
            // Each change has the whole text; the last one is the newest.
            "textDocument/didChange" => {
                params["contentChanges"].as_array().and_then(|changes| changes.last()?["text"].as_str())
            }
            "textDocument/didClose" => None,
            "textDocument/didSave" | "workspace/didChangeWatchedFiles" => {
                self.workspace.forget_programs();
                self.due = Some(Instant::now());
                return;
            }
            _ => return,
        };
        let Some((uri, path)) = document["uri"].as_str().and_then(|uri| Some((uri, path_of(uri)?))) else { return };
        if method == "textDocument/didClose" {
            self.open.remove(&path);
        } else if text.is_some() {
            self.open.insert(path.clone(), uri.to_string());
        } else {
            return;
        }
        self.workspace.set_text(&path, text.map(str::to_string));
        self.due = Some(Instant::now() + if method == "textDocument/didChange" { PAUSE } else { Duration::ZERO });
    }

    // Questions about a document.

    fn document(&self, params: &Value) -> Result<PathBuf, Failure> {
        let uri = params["textDocument"]["uri"].as_str().unwrap_or("");
        let path = path_of(uri).ok_or_else(|| (INVALID_PARAMS, format!("`{uri}` is not a file")))?;
        if self.open.contains_key(&path) || path.is_file() {
            return Ok(path);
        }
        Err((INVALID_PARAMS, format!("`{uri}` doesn't exist")))
    }

    fn in_document(
        &mut self,
        params: &Value,
        answer: impl FnOnce(&mut Self, &Program, FileId) -> Result<Value, Failure>,
    ) -> Result<Value, Failure> {
        let path = self.document(params)?;
        let (_, program) = self.workspace.program_of(&path);
        // Its diagnostics say why there is none, such as a `paco.mod` being edited.
        let Ok(program) = program.as_ref() else { return Ok(Value::Null) };
        let Some(file) = program.file(&path) else { return Ok(Value::Null) };
        answer(self, program, file)
    }

    fn at_position(
        &mut self,
        params: &Value,
        answer: impl FnOnce(&mut Self, &Program, FileId, usize) -> Result<Value, Failure>,
    ) -> Result<Value, Failure> {
        self.in_document(params, |server, program, file| {
            let offset = server.offset(&program.files[file.index()], program.text(file), &params["position"]);
            let offset = offset.ok_or_else(|| (INVALID_PARAMS, "`position` is not valid".to_string()))?;
            answer(server, program, file, offset)
        })
    }

    /// The byte order mark of `path` that the client doesn't count: an editor may
    /// take it out of a file it opens, so only a text the client sent has one.
    fn unseen<'a>(&self, path: &Path, text: &'a str) -> (&'a str, usize) {
        let unseen = if self.open.contains_key(path) { 0 } else { paco_span::mark_len(text) };
        (&text[unseen..], unseen)
    }

    fn range(&self, path: &Path, text: &str, start: usize, end: usize) -> Value {
        let (text, unseen) = self.unseen(path, text);
        self.encoding.range(text, start.saturating_sub(unseen), end.saturating_sub(unseen))
    }

    fn offset(&self, path: &Path, text: &str, position: &Value) -> Option<usize> {
        let (text, unseen) = self.unseen(path, text);
        Some(self.encoding.offset(text, position)? + unseen)
    }

    fn uri(&self, path: &Path) -> String {
        self.open.get(path).cloned().unwrap_or_else(|| uri_of(path))
    }

    /// `None` for what is in no file, such as the declarations the compiler
    /// adds to a program with benchmarks.
    fn location(&self, program: &Program, range: &FileRange) -> Option<Value> {
        let file = program.file(&range.path)?;
        if !self.open.contains_key(&range.path) && !range.path.is_file() {
            return None;
        }
        let place = self.range(&range.path, program.text(file), range.start, range.end);
        Some(json!({"uri": self.uri(&range.path), "range": place}))
    }

    fn hover(&self, program: &Program, file: FileId, offset: usize) -> Value {
        let text = program.text(file);
        let markdown = |code: &str, doc: &str| {
            let doc = if doc.is_empty() { String::new() } else { format!("\n\n---\n\n{doc}") };
            json!({"kind": "markdown", "value": format!("```paco\n{code}\n```{doc}")})
        };
        if let Some(used) = program.uses_at(file, offset).last() {
            let def = program.def(used.def);
            return json!({
                "contents": markdown(&described(def), &def.doc),
                "range": self.range(&program.files[file.index()], text, used.place.start, used.place.end),
            });
        }
        let index = &program.analysis.index;
        let Some((place, ty)) = index.type_at(file, offset) else { return Value::Null };
        if text[place.start..place.end].contains('\n') {
            return Value::Null;
        }
        json!({
            "contents": markdown(&type_text(ty), ""),
            "range": self.range(&program.files[file.index()], text, place.start, place.end),
        })
    }

    fn references(&mut self, params: &Value) -> Result<Value, Failure> {
        let with_declaration = params["context"]["includeDeclaration"].as_bool().unwrap_or(true);
        self.at_position(params, |server, program, file, offset| {
            let uses = program.uses_at(file, offset);
            let Some(used) = uses.last() else { return Ok(Value::Null) };
            let def = program.range(program.def(used.def).place);
            let found = server.workspace.references(&def, &program.files[file.index()]);
            let found = found.iter().filter(|found| with_declaration || found.kind != UseKind::Declaration);
            Ok(found.map(|found| server.file_location(&found.range)).collect())
        })
    }

    /// A place in a file that may be of another program.
    fn file_location(&self, range: &FileRange) -> Value {
        json!({"uri": self.uri(&range.path), "range": self.file_range(range)})
    }

    fn file_range(&self, range: &FileRange) -> Value {
        let text = self.workspace.current_text(&range.path);
        self.range(&range.path, &text, range.start, range.end)
    }

    fn highlights(&self, program: &Program, file: FileId, offset: usize) -> Value {
        let uses = program.uses_at(file, offset);
        let Some(used) = uses.last() else { return Value::Null };
        let same = program.analysis.index.uses_of(used.def).filter(|found| found.place.file == file);
        same.map(|found| {
            let kind = if matches!(found.kind, UseKind::Write | UseKind::Declaration) { 3 } else { 2 };
            json!({"range": self.range(&program.files[file.index()], program.text(file), found.place.start, found.place.end), "kind": kind})
        })
        .collect()
    }

    fn rename(&mut self, params: &Value) -> Result<Value, Failure> {
        let new_name = params["newName"].as_str().unwrap_or("").to_string();
        self.at_position(params, |server, program, file, offset| {
            let uses = program.uses_at(file, offset);
            let used =
                uses.last().ok_or_else(|| (REQUEST_FAILED, "there is no name of this project here".to_string()))?;
            let def = program.def(used.def);
            let edits = server.workspace.rename(&program.range(def.place), def.kind, &new_name);
            Ok(server.workspace_edit(&edits.map_err(|reason| (REQUEST_FAILED, reason))?))
        })
    }

    fn workspace_edit(&self, edits: &[FileEdit]) -> Value {
        let mut changes = serde_json::Map::new();
        for edit in edits {
            let of_file = changes.entry(self.uri(&edit.range.path)).or_insert_with(|| json!([]));
            if let Some(of_file) = of_file.as_array_mut() {
                of_file.push(json!({"range": self.file_range(&edit.range), "newText": edit.replacement}));
            }
        }
        json!({"changes": changes})
    }

    fn symbols(&self, program: &Program, file: FileId) -> Value {
        let (path, text) = (&program.files[file.index()], program.text(file));
        let symbol = |def: &Def, children: Vec<Value>| {
            json!({
                "name": def.name,
                "detail": def.signature.lines().next().unwrap_or("").trim_end_matches(" {"),
                "kind": symbol_kind(def.kind),
                "range": self.range(path, text, def.whole.start, def.whole.end),
                "selectionRange": self.range(path, text, def.place.start, def.place.end),
                "children": children,
            })
        };
        let items = program.analysis.index.outline(file).into_iter();
        items
            .map(|(item, parts)| symbol(item, parts.into_iter().map(|part| symbol(part, Vec::new())).collect()))
            .collect()
    }

    fn completion(&mut self, params: &Value) -> Result<Value, Failure> {
        let path = self.document(params)?;
        let text = self.workspace.current_text(&path);
        let offset = self.offset(&path, &text, &params["position"]);
        let offset = offset.ok_or_else(|| (INVALID_PARAMS, "`position` is not valid".to_string()))?;
        let Some(found) = complete(self.workspace.open(), &path, offset) else { return Ok(json!([])) };
        let word = self.range(&path, &text, found.word.0, found.word.1);
        self.offered_docs = found.candidates.iter().map(|candidate| candidate.doc.clone()).collect();
        let items = found.candidates.iter().enumerate().map(|(at, candidate)| {
            let mut item = json!({
                "label": candidate.name,
                "kind": candidate.kind.map_or(14, completion_kind),
                "textEdit": {"range": word, "newText": candidate.text},
                "sortText": format!("{}{}", candidate.rank, candidate.name),
                "data": at,
            });
            if !candidate.signature.is_empty() {
                item["detail"] = json!(candidate.signature.lines().next().unwrap_or("").trim_end_matches(" {"));
            }
            if let Some((place, import)) = &candidate.import {
                item["additionalTextEdits"] =
                    json!([{"range": self.range(&path, &text, *place, *place), "newText": import}]);
            }
            item
        });
        Ok(items.collect())
    }

    fn resolved(&self, item: &Value) -> Value {
        let mut item = item.clone();
        let at = item["data"].as_u64().and_then(|at| usize::try_from(at).ok());
        if let Some(doc) = at.and_then(|at| self.offered_docs.get(at)).filter(|doc| !doc.is_empty()) {
            item["documentation"] = json!({"kind": "markdown", "value": doc});
        }
        item
    }

    /// A document with a syntax error stays as it is: the diagnostics say why.
    fn formatting(&mut self, params: &Value) -> Result<Value, Failure> {
        let path = self.document(params)?;
        let text = self.workspace.current_text(&path);
        let Ok(formatted) = crate::format_source(&path, &text) else { return Ok(Value::Null) };
        if formatted == text {
            return Ok(json!([]));
        }
        Ok(json!([{"range": self.range(&path, &text, 0, text.len()), "newText": formatted}]))
    }

    fn code_actions(&mut self, params: &Value) -> Result<Value, Failure> {
        self.in_document(params, |server, program, file| {
            let text = program.text(file);
            let path = &program.files[file.index()];
            let offset = |position: &Value| server.offset(path, text, position).unwrap_or(0);
            let (from, to) = (offset(&params["range"]["start"]), offset(&params["range"]["end"]));
            let mut actions = Vec::new();
            let is_here = |found: &&Diagnostic| {
                let place = program.span(found.primary().span);
                place.file == file && place.start <= to && from <= place.end
            };
            let mut here: Vec<Diagnostic> = program.analysis.diagnostics.iter().filter(is_here).cloned().collect();
            let checked = fixes::Program {
                entry: &program.files[0],
                open: server.workspace.open(),
                sources: &program.analysis.sources,
            };
            checked.settle(&mut here);
            for found in &here {
                for fix in found.fixes() {
                    actions.push(json!({
                        "title": fix.title,
                        "kind": "quickfix",
                        "diagnostics": [server.diagnostic(program, found)],
                        "isPreferred": fix.applicability == Applicability::Mechanical,
                        "edit": server.workspace_edit(&checked.file_edits(&fix.edits)),
                    }));
                }
            }
            Ok(Value::Array(actions))
        })
    }

    // Diagnostics.

    fn diagnostic(&self, program: &Program, found: &Diagnostic) -> Value {
        let place = |span: Span| {
            let place = program.span(span);
            self.range(&program.files[place.file.index()], program.text(place.file), place.start, place.end)
        };
        let mut message = found.primary().message.clone();
        for note in found.notes() {
            message.push_str(&format!("\nnote: {note}"));
        }
        let severity = match found.severity() {
            Severity::Error => 1,
            Severity::Warning => 2,
            Severity::Note => 3,
            Severity::Help => 4,
        };
        let related: Vec<Value> = found
            .secondary()
            .iter()
            .filter_map(|label| {
                let path = program.files.get(label.span.file_id().index())?;
                let location = json!({"uri": self.uri(path), "range": place(label.span)});
                Some(json!({"location": location, "message": label.message}))
            })
            .collect();
        let mut diagnostic = json!({
            "range": place(found.primary().span),
            "severity": severity,
            "source": "paco",
            "message": message,
            "relatedInformation": related,
        });
        if !found.code().is_empty() {
            diagnostic["code"] = json!(found.code());
        }
        if found.lint_name() == Some("deprecated") {
            diagnostic["tags"] = json!([2]);
        }
        diagnostic
    }

    /// Analyses the program of every open document and shows what it reports.
    /// It stops when the client has sent something: a change makes the rest
    /// obsolete, and a request shouldn't wait.
    fn publish_diagnostics(&mut self, incoming: &Receiver<Value>, waiting: &mut VecDeque<Value>) {
        let mut found: HashMap<PathBuf, Vec<Value>> = HashMap::new();
        let mut open: Vec<PathBuf> = self.open.keys().cloned().collect();
        open.sort();
        let mut entries = HashSet::new();
        for path in open {
            let analysed = catch_unwind(AssertUnwindSafe(|| self.workspace.program_of(&path)));
            waiting.extend(incoming.try_iter());
            if !waiting.is_empty() {
                self.due = Some(Instant::now());
                return;
            }
            found.entry(path.clone()).or_default();
            let Ok((entry, program)) = analysed else {
                self.workspace.forget_programs();
                self.log(&format!("internal compiler error while checking `{}`", path.display()));
                continue;
            };
            if !entries.insert(entry) {
                continue;
            }
            match program.as_ref() {
                Ok(program) => {
                    for diagnostic in &program.analysis.diagnostics {
                        let Some(file) = program.files.get(diagnostic.primary().span.file_id().index()) else {
                            continue;
                        };
                        let shown = self.diagnostic(program, diagnostic);
                        let of_file = found.entry(file.clone()).or_default();
                        if !of_file.contains(&shown) {
                            of_file.push(shown);
                        }
                    }
                }
                Err(reason) => found.entry(path).or_default().push(json!({
                    "range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 0}},
                    "severity": 1,
                    "source": "paco",
                    "message": reason.trim_end(),
                })),
            }
        }
        for path in self.published.drain() {
            found.entry(path).or_default();
        }
        let mut found: Vec<_> = found.into_iter().collect();
        found.sort_by(|(left, _), (right, _)| left.cmp(right));
        for (path, diagnostics) in found {
            let uri = self.uri(&path);
            if !diagnostics.is_empty() || self.open.contains_key(&path) {
                self.published.insert(path);
            }
            self.send(&json!({
                "jsonrpc": "2.0",
                "method": "textDocument/publishDiagnostics",
                "params": {"uri": uri, "diagnostics": diagnostics},
            }));
        }
    }

    fn log(&mut self, message: &str) {
        self.send(&json!({
            "jsonrpc": "2.0",
            "method": "window/logMessage",
            "params": {"type": 1, "message": message},
        }));
    }
}

/// A definition as a hover shows it: its signature, or a local and its type.
fn described(def: &Def) -> String {
    match (def.kind, &def.ty) {
        (Kind::Local, Some(ty)) => format!("let {}: {}", def.name, type_text(ty)),
        (Kind::Local, None) => format!("let {}", def.name),
        (Kind::Param, Some(ty)) => format!("{}: {}", def.name, type_text(ty)),
        _ => def.signature.clone(),
    }
}

/// `SymbolKind` of the protocol.
fn symbol_kind(kind: Kind) -> u32 {
    match kind {
        Kind::Module => 2,
        Kind::Method => 6,
        Kind::Field => 8,
        Kind::Enum => 10,
        Kind::Trait => 11,
        Kind::Function => 12,
        Kind::Param | Kind::Local => 13,
        Kind::Const => 14,
        Kind::Variant => 22,
        Kind::Struct => 23,
        Kind::TypeParam | Kind::AssocType => 26,
    }
}

/// `CompletionItemKind` of the protocol.
fn completion_kind(kind: Kind) -> u32 {
    match kind {
        Kind::Method => 2,
        Kind::Function => 3,
        Kind::Field => 5,
        Kind::Param | Kind::Local => 6,
        Kind::Trait => 8,
        Kind::Module => 9,
        Kind::Enum => 13,
        Kind::Variant => 20,
        Kind::Const => 21,
        Kind::Struct => 22,
        Kind::TypeParam | Kind::AssocType => 25,
    }
}

/// The canonical path of a `file://` address.
fn path_of(uri: &str) -> Option<PathBuf> {
    let encoded = uri.strip_prefix("file://")?;
    let mut bytes = Vec::with_capacity(encoded.len());
    let mut rest = encoded.as_bytes();
    while let [first, tail @ ..] = rest {
        let escaped = tail.get(..2).filter(|_| *first == b'%').and_then(|digits| std::str::from_utf8(digits).ok());
        if let Some(byte) = escaped.and_then(|digits| u8::from_str_radix(digits, 16).ok()) {
            bytes.push(byte);
            rest = &tail[2..];
        } else {
            bytes.push(*first);
            rest = tail;
        }
    }
    let path = String::from_utf8(bytes).ok()?;
    // `/c:/dir` on Windows.
    let is_drive = path.as_bytes().get(2) == Some(&b':');
    Some(canonical(Path::new(if is_drive { &path[1..] } else { &path })))
}

fn uri_of(path: &Path) -> String {
    let text = path.to_string_lossy().replace('\\', "/");
    let text = text.strip_prefix("//?/").unwrap_or(&text);
    let mut uri = String::from(if text.starts_with('/') { "file://" } else { "file:///" });
    for byte in text.bytes() {
        if byte.is_ascii_alphanumeric() || b"/-_.~".contains(&byte) {
            uri.push(char::from(byte));
        } else {
            uri.push_str(&format!("%{byte:02X}"));
        }
    }
    uri
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_path_and_its_address_are_the_same_file() {
        let dir = std::env::temp_dir();
        let path = canonical(&dir).join("olá mundo#1.paco");
        assert_eq!(path_of(&uri_of(&path)), Some(path));
        assert_eq!(uri_of(Path::new(r"\\?\C:\a b\c.paco")), "file:///C%3A/a%20b/c.paco");
        assert_eq!(path_of("untitled:Untitled-1"), None);
    }
}
