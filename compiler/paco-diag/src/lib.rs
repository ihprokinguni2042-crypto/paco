//! Diagnostic collection and rendering primitives.

use std::collections::HashSet;
use std::fmt::Write as _;

use ariadne::Color;
use paco_span::{FileId, SourceMap, Span};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Severity {
    Error,
    Warning,
    Note,
    Help,
}

impl Severity {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Error => "error",
            Self::Warning => "warning",
            Self::Note => "note",
            Self::Help => "help",
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Label {
    pub span: Span,
    pub message: String,
}

impl Label {
    pub fn new(span: Span, message: impl Into<String>) -> Self {
        Self { span, message: message.into() }
    }
}

/// One replacement of the bytes `span` covers, in the unchanged source.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Edit {
    pub span: Span,
    pub replacement: String,
}

impl Edit {
    pub fn new(span: Span, replacement: impl Into<String>) -> Self {
        Self { span, replacement: replacement.into() }
    }
}

/// How much a fix can be trusted, the most first.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Applicability {
    /// Applying it can't change what a correct program means, and the compiler
    /// has nothing new against the result.
    Mechanical,
    /// It compiles, and changes behaviour or cost.
    Review,
    /// It has text that a person or a model must complete.
    Placeholder,
}

impl Applicability {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Mechanical => "mechanical",
            Self::Review => "review",
            Self::Placeholder => "placeholder",
        }
    }
}

/// A repair of what a diagnostic is about, which has at most two.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Fix {
    pub title: String,
    pub edits: Vec<Edit>,
    pub applicability: Applicability,
}

pub const MAX_FIXES: usize = 2;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Diagnostic {
    code: String,
    severity: Severity,
    primary: Label,
    secondary: Vec<Label>,
    notes: Vec<String>,
    fixes: Vec<Fix>,
    lint: Option<&'static str>,
    /// What only the JSON output has, beside what every diagnostic has.
    fields: Vec<(&'static str, String)>,
}

impl Diagnostic {
    /// Every place that the diagnostic has something to say about.
    pub fn spans(&self) -> impl Iterator<Item = Span> {
        let labels = std::iter::once(&self.primary).chain(&self.secondary).map(|label| label.span);
        let edits = self.fixes.iter().flat_map(|fix| &fix.edits).map(|edit| edit.span);
        labels.chain(edits)
    }

    /// Every text of the diagnostic that may name something of the program.
    fn texts_mut(&mut self) -> impl Iterator<Item = &mut String> {
        let labels = std::iter::once(&mut self.primary).chain(&mut self.secondary).map(|label| &mut label.message);
        let fixes = self.fixes.iter_mut().flat_map(|fix| {
            std::iter::once(&mut fix.title).chain(fix.edits.iter_mut().map(|edit| &mut edit.replacement))
        });
        let fields = self.fields.iter_mut().map(|(_, value)| value);
        labels.chain(&mut self.notes).chain(fixes).chain(fields)
    }

    pub fn new(code: impl Into<String>, severity: Severity, span: Span, message: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            severity,
            primary: Label::new(span, message),
            secondary: Vec::new(),
            notes: Vec::new(),
            fixes: Vec::new(),
            lint: None,
            fields: Vec::new(),
        }
    }

    /// A warning that `#[allow(name)]` silences.
    pub fn lint(code: impl Into<String>, name: &'static str, span: Span, message: impl Into<String>) -> Self {
        Self { lint: Some(name), ..Self::new(code, Severity::Warning, span, message) }
    }

    pub fn error(code: impl Into<String>, span: Span, message: impl Into<String>) -> Self {
        Self::new(code, Severity::Error, span, message)
    }

    pub fn warning(code: impl Into<String>, span: Span, message: impl Into<String>) -> Self {
        Self::new(code, Severity::Warning, span, message)
    }

    pub fn code(&self) -> &str {
        &self.code
    }

    pub fn severity(&self) -> Severity {
        self.severity
    }

    pub fn primary(&self) -> &Label {
        &self.primary
    }

    pub fn secondary(&self) -> &[Label] {
        &self.secondary
    }

    pub fn notes(&self) -> &[String] {
        &self.notes
    }

    /// The name of the lint this diagnostic is.
    pub fn lint_name(&self) -> Option<&'static str> {
        self.lint
    }

    /// The value of a field that [`Self::with_field`] added.
    pub fn field(&self, name: &str) -> Option<&str> {
        self.fields.iter().find(|(field, _)| *field == name).map(|(_, value)| value.as_str())
    }

    pub fn fixes(&self) -> &[Fix] {
        &self.fixes
    }

    pub fn fixes_mut(&mut self) -> &mut [Fix] {
        &mut self.fixes
    }

    pub fn with_fix(mut self, applicability: Applicability, title: impl Into<String>, edits: Vec<Edit>) -> Self {
        self.add_fix(Fix { title: title.into(), edits, applicability });
        self
    }

    /// Keeps the [`MAX_FIXES`] that can be trusted the most, in that order.
    pub fn add_fix(&mut self, fix: Fix) {
        self.fixes.push(fix);
        self.sort_fixes();
        self.fixes.truncate(MAX_FIXES);
    }

    /// After a change to how much one can be trusted.
    pub fn sort_fixes(&mut self) {
        self.fixes.sort_by_key(|fix| fix.applicability);
    }

    /// Makes it an error with another code and message, about the same place.
    pub fn refuse(&mut self, code: impl Into<String>, message: impl Into<String>) {
        self.code = code.into();
        self.severity = Severity::Error;
        self.set_message(message);
    }

    pub fn set_message(&mut self, message: impl Into<String>) {
        self.primary.message = message.into();
    }

    pub fn with_secondary(mut self, span: Span, message: impl Into<String>) -> Self {
        self.secondary.push(Label::new(span, message));
        self
    }

    pub fn with_note(mut self, note: impl Into<String>) -> Self {
        self.notes.push(note.into());
        self
    }

    /// Adds a field to the JSON object of the diagnostic.
    pub fn with_field(mut self, name: &'static str, value: impl Into<String>) -> Self {
        self.fields.push((name, value.into()));
        self
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Reporter {
    diagnostics: Vec<Diagnostic>,
    /// Where there has been a diagnostic, so that only one at the same place is
    /// compared with the others.
    places: HashSet<Span>,
    written_names: Vec<(String, String)>,
    /// The files of other projects, whose lints are not this one's to fix.
    quiet: Vec<FileId>,
}

impl Reporter {
    pub fn new() -> Self {
        Self::default()
    }

    /// Names the compiler gave to types, each with the one the source has,
    /// which every diagnostic shows in its place.
    pub fn write_names(&mut self, names: Vec<(String, String)>) {
        self.written_names = names;
    }

    pub fn push(&mut self, diagnostic: Diagnostic) {
        // A module can be checked more than once on the way to a binary, and the
        // place of `place op= value` is read and written.
        let repeated = !self.places.insert(diagnostic.primary.span) && self.diagnostics.contains(&diagnostic);
        let quiet = diagnostic.lint.is_some() && self.quiet.contains(&diagnostic.primary.span.file_id());
        if !repeated && !quiet {
            self.diagnostics.push(diagnostic);
        }
    }

    /// Ignores the lints of `file` from now on.
    pub fn ignore_lints_in(&mut self, file: FileId) {
        self.quiet.push(file);
    }

    pub fn has_warnings(&self) -> bool {
        self.diagnostics.iter().any(|diagnostic| diagnostic.severity == Severity::Warning)
    }

    pub fn retain(&mut self, keep: impl FnMut(&Diagnostic) -> bool) {
        self.diagnostics.retain(keep);
    }

    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }

    pub fn diagnostics_mut(&mut self) -> &mut [Diagnostic] {
        &mut self.diagnostics
    }

    pub fn has_errors(&self) -> bool {
        self.diagnostics.iter().any(|diagnostic| diagnostic.severity == Severity::Error)
    }

    pub fn emit_to_string(&self, sources: &SourceMap) -> String {
        let mut output = String::new();
        let _adapter_marker = Color::Red;
        for diagnostic in self.sorted(sources) {
            render_diagnostic(&mut output, sources, &diagnostic);
        }
        output
    }

    /// One JSON object per diagnostic and line, for tools and agents.
    pub fn emit_json(&self, sources: &SourceMap) -> String {
        let mut output = String::new();
        for diagnostic in self.sorted(sources) {
            render_json(&mut output, sources, &diagnostic);
        }
        output
    }

    fn sorted(&self, sources: &SourceMap) -> Vec<Diagnostic> {
        let mut diagnostics = self.diagnostics.clone();
        for text in diagnostics.iter_mut().flat_map(Diagnostic::texts_mut) {
            for (name, written) in &self.written_names {
                if text.contains(name) {
                    *text = text.replace(name, written);
                }
            }
        }
        diagnostics.sort_by_key(|diagnostic| {
            let span = sources.in_file(diagnostic.primary.span).unwrap_or(diagnostic.primary.span);
            (span.file_id(), span.start(), span.end(), diagnostic.code.clone())
        });
        diagnostics
    }
}

fn json_string(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    out.push('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn json_location(sources: &SourceMap, span: Span) -> String {
    match sources.location(span).ok().zip(sources.in_file(span)) {
        Some((location, span)) => format!(
            "\"file\":{},\"line\":{},\"column\":{},\"end_line\":{},\"end_column\":{},\"start\":{},\"end\":{}",
            json_string(&location.file_name),
            location.start.line,
            location.start.column,
            location.end.line,
            location.end.column,
            span.start(),
            span.end()
        ),
        None => "\"file\":null,\"line\":null,\"column\":null,\"end_line\":null,\"end_column\":null,\"start\":null,\
                   \"end\":null"
            .to_string(),
    }
}

fn render_json(output: &mut String, sources: &SourceMap, diagnostic: &Diagnostic) {
    let labels: Vec<String> = diagnostic
        .secondary
        .iter()
        .map(|label| format!("{{\"message\":{},{}}}", json_string(&label.message), json_location(sources, label.span)))
        .collect();
    let notes: Vec<String> = diagnostic.notes.iter().map(|note| json_string(note)).collect();
    let fixes: Vec<String> = diagnostic
        .fixes
        .iter()
        .enumerate()
        .map(|(index, fix)| {
            let edits: Vec<String> = fix
                .edits
                .iter()
                .map(|edit| {
                    let span = sources.in_file(edit.span).unwrap_or(edit.span);
                    let file = sources.file_name(span.file_id()).map_or("null".to_string(), json_string);
                    format!(
                        "{{\"file\":{file},\"start\":{},\"end\":{},\"replacement\":{}}}",
                        span.start(),
                        span.end(),
                        json_string(&edit.replacement)
                    )
                })
                .collect();
            format!(
                "{{\"rank\":{},\"title\":{},\"applicability\":\"{}\",\"edits\":[{}]}}",
                index + 1,
                json_string(&fix.title),
                fix.applicability.as_str(),
                edits.join(",")
            )
        })
        .collect();
    let fields: Vec<String> =
        diagnostic.fields.iter().map(|(name, value)| format!(",\"{name}\":{}", json_string(value))).collect();
    let _ = writeln!(
        output,
        "{{\"type\":\"diagnostic\",\"code\":{},\"severity\":{},\"message\":{},{},\"labels\":[{}],\"notes\":[{}],\
         \"fixes\":[{}]{}{}}}",
        json_string(&diagnostic.code),
        json_string(diagnostic.severity.as_str()),
        json_string(&diagnostic.primary.message),
        json_location(sources, diagnostic.primary.span),
        labels.join(","),
        notes.join(","),
        fixes.join(","),
        diagnostic.lint.map(|name| format!(",\"lint\":{}", json_string(name))).unwrap_or_default(),
        fields.concat()
    );
}

fn render_diagnostic(output: &mut String, sources: &SourceMap, diagnostic: &Diagnostic) {
    let location = sources.location(diagnostic.primary.span).ok();
    let _ = write!(output, "{}[{}]", diagnostic.severity.as_str(), diagnostic.code);

    if let Some(location) = location {
        let _ = write!(output, " {}:{}:{}", location.file_name, location.start.line, location.start.column);
    }

    let _ = writeln!(output, ": {}", diagnostic.primary.message);

    for label in &diagnostic.secondary {
        if let Ok(location) = sources.location(label.span) {
            let _ = writeln!(
                output,
                "  note at {}:{}:{}: {}",
                location.file_name, location.start.line, location.start.column, label.message
            );
        }
    }

    for note in &diagnostic.notes {
        let _ = writeln!(output, "  note: {note}");
    }

    for fix in &diagnostic.fixes {
        let _ = writeln!(output, "  fix ({}): {}", fix.applicability.as_str(), fix.title);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use paco_span::SourceMap;

    #[test]
    fn comptime_error_renders_with_the_failing_expressions_source_span() {
        let mut sources = SourceMap::new();
        let file = sources.add_file("main.paco", "fn main() {\n    comptime { read_file(\"x\") }\n}\n");
        let span = Span::new(file, 16, 34);

        let mut reporter = Reporter::new();
        reporter.push(Diagnostic::error(
            "PACO-E0350",
            span,
            "comptime evaluation failed: I/O is not allowed inside `comptime`",
        ));

        let output = reporter.emit_to_string(&sources);
        assert!(output.contains("PACO-E0350"));
        assert!(output.contains("main.paco:2:5"));
        assert!(output.contains("comptime evaluation failed"));
    }
}
