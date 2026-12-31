//! The output contract of `--json` (`docs/compiler/architecture.md` §17.3):
//! a header line, one object per line, and a `result` line on every path.

use std::cell::RefCell;
use std::panic::{AssertUnwindSafe, catch_unwind};

use paco_diag::{Reporter, Severity};
use paco_span::SourceMap;
use serde_json::{Map, Value, json};

use crate::{Cli, Commands, DriverOutput, run_command};

/// Raised when a field is removed or changes meaning, not when one is added.
const SCHEMA: u32 = 1;

/// `paco run` leaves stdout to the program.
pub const RUN_HAS_NO_JSON: &str =
    "paco run has no --json: its stdout is the program's. Use paco build --json, then run the artifact.";

#[derive(Default)]
struct Report {
    lines: Vec<String>,
    result: Map<String, Value>,
    errors: usize,
    warnings: usize,
}

thread_local! {
    static REPORT: RefCell<Option<Report>> = const { RefCell::new(None) };
}

/// Whether the command running on this thread was given `--json`.
pub(crate) fn active() -> bool {
    REPORT.with_borrow(Option::is_some)
}

fn with(change: impl FnOnce(&mut Report)) {
    REPORT.with_borrow_mut(|report| {
        if let Some(report) = report {
            change(report);
        }
    });
}

/// Adds a payload object, which must have a `type`.
pub(crate) fn push(object: &Value) {
    with(|report| report.lines.push(object.to_string()));
}

/// Adds a field to the `result` object.
pub(crate) fn result(name: &str, value: impl Into<Value>) {
    with(|report| {
        report.result.insert(name.to_string(), value.into());
    });
}

pub(crate) fn diagnostics(reporter: &Reporter, sources: &SourceMap) {
    let count = |severity| reporter.diagnostics().iter().filter(|found| found.severity() == severity).count();
    with(|report| {
        report.errors += count(Severity::Error);
        report.warnings += count(Severity::Warning);
        report.lines.extend(reporter.emit_json(sources).lines().map(str::to_string));
    });
}

/// The lines, errors and warnings reported so far.
pub(crate) fn mark() -> [usize; 3] {
    REPORT.with_borrow(|report| report.as_ref().map_or([0; 3], |now| [now.lines.len(), now.errors, now.warnings]))
}

/// Forgets what was reported after `mark`.
pub(crate) fn rewind([lines, errors, warnings]: [usize; 3]) {
    with(|report| {
        report.lines.truncate(lines);
        (report.errors, report.warnings) = (errors, warnings);
    });
}

/// Copies the lines reported so far into `report`.
pub(crate) fn save(report: &mut crate::cache::Report) {
    with(|current| {
        report.lines.clone_from(&current.lines);
        (report.errors, report.warnings) = (current.errors, current.warnings);
    });
}

/// Reports what `save` copied.
pub(crate) fn restore(report: &crate::cache::Report) {
    with(|current| {
        current.lines.extend_from_slice(&report.lines);
        current.errors += report.errors;
        current.warnings += report.warnings;
    });
}

/// Runs a command given `--json`: everything it says, and its exit status.
/// What it would have printed to stdout for a person is dropped.
pub fn run_json(cli: Cli) -> (DriverOutput, i32) {
    crate::deep_stack::with_deep_stack(|| run_reporting(cli)).unwrap_or_else(|error| {
        (DriverOutput { stdout: usage_error(error.trim_start_matches("error: ")), stderr: String::new() }, 1)
    })
}

fn run_reporting(cli: Cli) -> (DriverOutput, i32) {
    let counts_diagnostics = matches!(cli.command, Commands::Build { .. } | Commands::Check { .. });
    REPORT.set(Some(Report::default()));
    let outcome = catch_unwind(AssertUnwindSafe(|| run_command(cli)));
    let mut report = REPORT.take().unwrap_or_default();
    let (stderr, error, status) = match outcome {
        Ok(Ok(output)) => (output.stderr, None, 0),
        // A command that failed because of its diagnostics has already reported them.
        Ok(Err(message)) => (String::new(), Some(message).filter(|message| !message.is_empty()), 1),
        Err(_) => (String::new(), Some("internal compiler error; see stderr".to_string()), 101),
    };
    if counts_diagnostics {
        report.result.insert("errors".to_string(), report.errors.into());
        report.result.insert("warnings".to_string(), report.warnings.into());
    }
    let stdout = document(&report.lines, error.as_deref(), report.result, status == 0);
    (DriverOutput { stdout, stderr }, status)
}

/// What `--json` prints when the command did not start, as when its arguments are wrong.
pub fn usage_error(message: &str) -> String {
    document(&[], Some(message), Map::new(), false)
}

fn document(lines: &[String], error: Option<&str>, fields: Map<String, Value>, ok: bool) -> String {
    let mut out = format!("{}\n", json!({"type": "paco", "version": env!("CARGO_PKG_VERSION"), "schema": SCHEMA}));
    for line in lines {
        out.push_str(line);
        out.push('\n');
    }
    if let Some(message) = error {
        out.push_str(&format!("{}\n", json!({"type": "error", "message": message.trim_end()})));
    }
    let mut result = Map::from_iter([("type".to_string(), json!("result")), ("ok".to_string(), json!(ok))]);
    result.extend(fields);
    out.push_str(&format!("{}\n", Value::Object(result)));
    out
}
