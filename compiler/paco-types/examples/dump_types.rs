//! `dump_types types <file> <prelude file>...`: the text that `selfhost/` must
//! print for the same files, as `paco-syntax`'s example does for the tokens
//! and the syntax tree.

use std::{fmt::Write as _, process::ExitCode};

use paco_diag::{Diagnostic, Reporter};
use paco_span::{SourceMap, Span};
use paco_syntax::{ast::Module, lex::lex, parse::parse_unplaced};
use paco_types::{Dim, Type, Written, written_types};

/// The errors that `selfhost/` finds in a type so far.
const PORTED: [&str; 13] = [
    "PACO-E0306",
    "PACO-E0310",
    "PACO-E0316",
    "PACO-E0328",
    "PACO-E0329",
    "PACO-E0338",
    "PACO-E0340",
    "PACO-E0347",
    "PACO-E0349",
    "PACO-E0361",
    "PACO-E0362",
    "PACO-E0367",
    "PACO-E0368",
];

#[allow(dead_code, reason = "the differential test includes this file as a module and calls `run`")]
fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [command, path, prelude @ ..] = args.as_slice() else {
        eprintln!("usage: dump_types types <file> <prelude file>...");
        return ExitCode::from(2);
    };
    let mut sources = Vec::new();
    for path in std::iter::once(path).chain(prelude) {
        match std::fs::read_to_string(path) {
            Ok(source) => sources.push(source),
            Err(error) => {
                eprintln!("{path}: {error}");
                return ExitCode::from(2);
            }
        }
    }
    match run(command, path, &sources[0], &parse_prelude(&sources[1..])) {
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

/// The files of the prelude as the one module they are to the type checker.
pub fn parse_prelude(sources: &[String]) -> Module {
    let mut items = Vec::new();
    for (index, source) in sources.iter().enumerate() {
        let mut reporter = Reporter::new();
        let file = u32::try_from(index + 1).expect("the prelude has few files");
        let tokens = lex(source, paco_span::FileId::new(file), &mut reporter);
        items.extend(parse_unplaced(&tokens, &mut reporter).expect("the prelude has no errors").items);
    }
    Module { name: None, items, span: Span::new_root(0, 0) }
}

/// The types and bounds written in the declarations of `source`, then the errors in
/// them; or the diagnostics when it does not parse.
pub fn run(_command: &str, path: &str, source: &str, prelude: &Module) -> Result<String, String> {
    let mut sources = SourceMap::new();
    let file = sources.add_file(path, source);
    let mut reporter = Reporter::new();
    let tokens = lex(source, file, &mut reporter);
    let module = parse_unplaced(&tokens, &mut reporter);
    let (Ok(module), false) = (module, reporter.has_errors()) else {
        return Err(reporter.emit_to_string(&sources));
    };
    let mut found = Reporter::new();
    let types = written_types(&module, &[(String::new(), prelude)], &mut found);
    let mut ported = Reporter::new();
    for diagnostic in found.diagnostics().iter().filter(|diagnostic| is_ported(diagnostic)) {
        ported.push(diagnostic.clone());
    }
    Ok(dump_types(&types) + &ported.emit_to_string(&sources))
}

/// Whether `selfhost/` reports it too. `PACO-E0340` is also what a type that
/// doesn't satisfy a bound has, of a parameter or of a trait's associated type,
/// which comes later.
fn is_ported(diagnostic: &Diagnostic) -> bool {
    let is_of_a_bound =
        ["`, required by `", "` requires `"].iter().any(|text| diagnostic.primary().message.contains(text));
    PORTED.contains(&diagnostic.code()) && !is_of_a_bound
}

/// One type per line, in source order: `<start>..<end> <type>`. Below it, two
/// spaces deeper, the canonical form of each dimension expression in it. A
/// bound is `<start>..<end> <parameter>: <trait's identity>`, with each type in
/// it on a line below: ` <type>` or ` <name> = <type>`. A `methods T: Trait`
/// block is `<start>..<end> methods <target>: <trait's identity>`, with the same
/// lines below, and one for each method that it defines, ` <name>: fn(..) -> <type>`,
/// as the trait asks for it.
fn dump_types(written: &[(Span, Written)]) -> String {
    let mut out = String::new();
    let dump_assoc = |out: &mut String, assoc: &[(String, Type)]| {
        for (name, ty) in assoc {
            let _ = write!(out, " {name} = ");
            dump_type(out, ty);
        }
    };
    for (span, written) in written {
        let _ = write!(out, "{}..{} ", span.start(), span.end());
        match written {
            Written::Type(ty) => dump_type(&mut out, ty),
            Written::Bound { param, trait_id, args, assoc } => {
                let _ = writeln!(out, "{param}: {trait_id}");
                for arg in args {
                    out.push(' ');
                    dump_type(&mut out, arg);
                }
                dump_assoc(&mut out, assoc);
            }
            Written::Impl { target, trait_id, args, assoc, wanted } => {
                let _ = writeln!(out, "methods {}: {trait_id}", target.name());
                for arg in args {
                    out.push(' ');
                    dump_type(&mut out, arg);
                }
                dump_assoc(&mut out, assoc);
                for (name, signature) in wanted {
                    let _ = writeln!(out, " {name}: {signature}");
                }
            }
        }
    }
    out
}

fn dump_type(out: &mut String, ty: &Type) {
    let _ = writeln!(out, "{}", ty.name());
    dump_dims(out, ty);
}

fn dump_dims(out: &mut String, ty: &Type) {
    match ty {
        Type::Dim(Dim::Const(expr)) => {
            let _ = writeln!(out, "  {}", expr.normal_form());
        }
        Type::Struct(_, args) | Type::Enum(_, args) | Type::Tuple(args) | Type::Array(args) | Type::Pack(args) => {
            args.iter().for_each(|arg| dump_dims(out, arg));
        }
        Type::Borrow { ty, .. } | Type::RawPointer { ty, .. } | Type::Slice(ty) => dump_dims(out, ty),
        Type::Fn(params, return_ty, ..) => {
            params.iter().chain([return_ty.as_ref()]).for_each(|ty| dump_dims(out, ty));
        }
        _ => {}
    }
}
