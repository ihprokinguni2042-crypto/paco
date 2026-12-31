//! `dump_names resolve <file>` and `dump_names locals <file>`: the text that `selfhost/`
//! must print for the same file, as `paco-syntax`'s example does for the
//! tokens and the syntax tree.

use std::{fmt::Write as _, process::ExitCode};

use paco_diag::Reporter;
use paco_resolve::{Locals, resolve_locals, resolve_module};
use paco_span::SourceMap;
use paco_syntax::{lex::lex, parse::parse_unplaced};

#[allow(dead_code, reason = "the differential test includes this file as a module and calls `run`")]
fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [command, path] = args.as_slice() else {
        eprintln!("usage: dump_names resolve|locals <file>");
        return ExitCode::from(2);
    };
    let source = match std::fs::read_to_string(path) {
        Ok(source) => source,
        Err(error) => {
            eprintln!("{path}: {error}");
            return ExitCode::from(2);
        }
    };
    match run(command, path, &source) {
        Ok(text) => {
            print!("{text}");
            ExitCode::SUCCESS
        }
        Err(diagnostics) => {
            eprint!("{diagnostics}");
            ExitCode::FAILURE
        }
    }
}

/// The locals of `source`, or nothing for `resolve`, which only reports; or
/// the diagnostics when it has errors.
pub fn run(command: &str, path: &str, source: &str) -> Result<String, String> {
    let mut sources = SourceMap::new();
    let file = sources.add_file(path, source);
    let mut reporter = Reporter::new();
    let tokens = lex(source, file, &mut reporter);
    let mut text = String::new();
    if let Ok(module) = parse_unplaced(&tokens, &mut reporter) {
        if command == "resolve" {
            let _ = resolve_module(&module, &mut reporter);
        } else {
            text = dump_locals(&resolve_locals([&module]));
        }
    }
    if reporter.has_errors() { Err(reporter.emit_to_string(&sources)) } else { Ok(text) }
}

/// One occurrence of a local per line, in source order:
/// `<start>..<end> <name> #<id>`.
pub fn dump_locals(locals: &Locals) -> String {
    let mut occurrences: Vec<_> =
        locals.occurrences().map(|(name, span, id)| (span.start(), span.end(), name, id.0)).collect();
    occurrences.sort_unstable();
    occurrences.iter().fold(String::new(), |mut out, (start, end, name, id)| {
        let _ = writeln!(out, "{start}..{end} {name} #{id}");
        out
    })
}
