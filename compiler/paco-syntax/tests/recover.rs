//! `parse_module_recovering`: what is left of a file that is being written.

use paco_diag::Reporter;
use paco_span::FileId;
use paco_syntax::{
    ast::{Item, Module, Stmt},
    lex::lex,
    parse::{parse_module_recovering, parse_unplaced},
};

fn recover(source: &str) -> (Module, Vec<String>) {
    let mut reporter = Reporter::new();
    let tokens = lex(source, FileId::ROOT, &mut reporter);
    let module = parse_module_recovering(&tokens, &mut reporter);
    (module, reporter.diagnostics().iter().map(|found| found.primary().message.clone()).collect())
}

/// The names of the functions and types, with a type's fields and methods.
fn outline(module: &Module) -> Vec<String> {
    let mut names = Vec::new();
    for item in &module.items {
        match item {
            Item::Fn(function) => names.push(format!("{}/{}", function.name, function.body.stmts.len())),
            Item::Struct(decl) => {
                names.push(decl.name.clone());
                names.extend(decl.fields.iter().map(|field| format!(".{}", field.name)));
                names.extend(decl.methods.iter().map(|method| format!(".{}()", method.name)));
            }
            Item::Enum(decl) => {
                names.push(decl.name.clone());
                names.extend(decl.variants.iter().map(|variant| format!("::{}", variant.name)));
            }
            _ => {}
        }
    }
    names
}

#[test]
fn a_broken_statement_leaves_the_others() {
    let (module, errors) = recover("fn main() {\n    let a = 1;\n    a.\n    let b = 2;\n    b;\n}\nfn next() {}\n");
    assert_eq!(outline(&module), ["main/3", "next/0"]);
    assert_eq!(errors, ["expected field or method name"]);
}

#[test]
fn an_open_call_ends_at_the_next_let() {
    let (module, errors) = recover("fn main() {\n    print(\n    let b = 2;\n    b;\n}\n");
    assert_eq!(outline(&module), ["main/2"]);
    assert_eq!(errors.len(), 1);
}

#[test]
fn a_broken_inner_block_leaves_the_outer_statement() {
    let (module, _) = recover("fn main() {\n    if true {\n        1 +\n    }\n    let b = 2;\n}\n");
    assert_eq!(outline(&module), ["main/2"]);
}

#[test]
fn a_broken_match_arm_leaves_out_the_match() {
    let (module, _) = recover("fn main() {\n    match a {\n        1 => a.\n    }\n    let b = 2;\n}\nfn next() {}\n");
    assert_eq!(outline(&module), ["main/1", "next/0"]);
    assert!(matches!(&module.items[0], Item::Fn(main) if matches!(main.body.stmts[0], Stmt::Let(_))));
}

#[test]
fn a_missing_brace_ends_the_body_at_the_next_item() {
    let (module, errors) = recover("fn main() {\n    let a = 1;\n\nfn next() {}\n");
    assert_eq!(outline(&module), ["main/1", "next/0"]);
    assert_eq!(errors, ["expected `}` after block"]);
    let (module, _) = recover("struct P {\n    x: i64,\n\npub struct Q { y: i64 }\nfn next() {}\n");
    assert_eq!(outline(&module), ["P", ".x", "Q", ".y", "next/0"]);
}

#[test]
fn a_broken_member_leaves_the_rest_of_the_type() {
    let (module, _) =
        recover("struct P {\n    x: i64,\n    y\n    fn sum(&self) -> i64 { self.x }\n}\nenum E { A, 3, B }\n");
    assert_eq!(outline(&module), ["P", ".x", ".sum()", "E", "::A", "::B"]);
}

#[test]
fn a_broken_item_leaves_the_next_one() {
    let (module, _) = recover("fn (a: i64) { 1 }\n}\nfn next() {}\nuse\nstruct P { x: i64 }\n");
    assert_eq!(outline(&module), ["next/0", "P", ".x"]);
}

#[test]
fn a_file_without_errors_parses_the_same() {
    for (_, source) in stdlib() {
        let mut reporter = Reporter::new();
        let tokens = lex(&source, FileId::ROOT, &mut reporter);
        let module = parse_unplaced(&tokens, &mut reporter).unwrap();
        assert_eq!(module, parse_module_recovering(&tokens, &mut reporter));
    }
}

#[test]
fn any_prefix_and_any_missing_token_ends_with_an_error_or_a_module() {
    for (name, source) in stdlib() {
        let tokens = lex(&source, FileId::ROOT, &mut Reporter::new());
        for index in (0..tokens.len() - 1).step_by(37) {
            let mut missing = tokens.clone();
            missing.remove(index);
            parse_module_recovering(&missing, &mut Reporter::new());
            let mut prefix = tokens[..index].to_vec();
            prefix.extend(tokens.last().cloned());
            let mut reporter = Reporter::new();
            parse_module_recovering(&prefix, &mut reporter);
            assert!(
                reporter.diagnostics().len() < 40,
                "{name}: {} errors at token {index}",
                reporter.diagnostics().len()
            );
        }
    }
}

fn stdlib() -> Vec<(String, String)> {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../stdlib/core");
    let paths =
        std::fs::read_dir(dir).expect("the source has it").map(|entry| entry.expect("the source has it").path());
    paths.map(|path| (path.display().to_string(), std::fs::read_to_string(path).expect("the source has it"))).collect()
}
