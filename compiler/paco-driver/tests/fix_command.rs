//! `paco fix`: the mechanical fixes are made, the others are only shown, and a
//! second run has nothing to do.

use std::path::Path;
use std::process::Command;

use serde_json::{Value, json};
use tempfile::TempDir;

struct Fixed {
    text: String,
    stdout: String,
    stderr: String,
    succeeded: bool,
}

fn run(dir: &Path, args: &[&str]) -> (String, String, bool) {
    let output = Command::new(env!("CARGO_BIN_EXE_paco")).args(args).current_dir(dir).output().expect("paco runs");
    let text = |bytes| String::from_utf8(bytes).expect("the output is text");
    (text(output.stdout), text(output.stderr), output.status.success())
}

fn program(source: &str) -> TempDir {
    let dir = TempDir::new().expect("a directory");
    std::fs::write(dir.path().join("main.paco"), source).expect("it is there");
    dir
}

/// `paco fix main.paco`, and what the file holds then.
fn fix(source: &str) -> Fixed {
    let dir = program(source);
    let (stdout, stderr, succeeded) = run(dir.path(), &["fix", "main.paco"]);
    let text = std::fs::read_to_string(dir.path().join("main.paco")).expect("it is there");
    Fixed { text, stdout, stderr, succeeded }
}

/// The fixes `paco check --json` gives, of every diagnostic.
fn offered(source: &str) -> Vec<Value> {
    let dir = program(source);
    let (stdout, ..) = run(dir.path(), &["check", "main.paco", "--json"]);
    let lines = stdout.lines().map(|line| serde_json::from_str::<Value>(line).expect("it is there"));
    lines.filter_map(|line| line["fixes"].as_array().cloned()).flatten().collect()
}

/// `source` with the edits of a fix.
fn with(source: &str, fix: &Value) -> String {
    let mut text = source.to_string();
    for edit in fix["edits"].as_array().expect("it is there").iter().rev() {
        let at = |name: &str| edit[name].as_u64().expect("it is there") as usize;
        text.replace_range(at("start")..at("end"), edit["replacement"].as_str().expect("it is there"));
    }
    text
}

fn the_fix(source: &str) -> (Value, Value, String) {
    let fixes = offered(source);
    let [fix] = fixes.as_slice() else { panic!("one fix: {fixes:?}") };
    (fix["applicability"].clone(), fix["title"].clone(), with(source, fix))
}

#[test]
fn a_missing_import_is_added_and_a_second_run_changes_nothing() {
    let dir = program("use stdlib::fs;\n\nfn main() {\n    let _ = io::write(\"hi\");\n}\n");
    let (stdout, stderr, succeeded) = run(dir.path(), &["fix"]);
    assert!(succeeded, "{stdout}{stderr}");
    // Each place is one of the file as it was.
    let fixed = "fixed PACO-E1001 main.paco:4:13: import `stdlib::io`\nfixed PACO-E0302 main.paco:4:23: insert `&`\n";
    assert_eq!(stdout, fixed);
    let text = std::fs::read_to_string(dir.path().join("main.paco")).expect("it is there");
    assert!(text.starts_with("use stdlib::fs;\nuse stdlib::io;\n\nfn main"), "{text}");
    assert_eq!(run(dir.path(), &["fix"]), (String::new(), String::new(), true));
    assert_eq!(std::fs::read_to_string(dir.path().join("main.paco")).expect("it is there"), text);
}

#[test]
fn a_missing_import_is_added_after_a_byte_order_mark() {
    let dir = program("\u{feff}fn main() {\n    let _ = io::write(&\"hi\");\n}\n");
    let (stdout, stderr, succeeded) = run(dir.path(), &["fix"]);
    assert!(succeeded, "{stdout}{stderr}");
    let text = std::fs::read_to_string(dir.path().join("main.paco")).expect("it is there");
    assert!(text.starts_with("\u{feff}use stdlib::io;\n\nfn main"), "{text:?}");
}

#[test]
fn a_dry_run_says_the_same_and_changes_no_file() {
    let source = "fn main() {\n    let x = 1\n    let _ = x;\n}\n";
    let dir = program(source);
    let (dry, ..) = run(dir.path(), &["fix", "--dry-run"]);
    assert_eq!(dry, "fixed PACO-E0115 main.paco:2:14: insert `;` here\n");
    assert_eq!(std::fs::read_to_string(dir.path().join("main.paco")).expect("it is there"), source);
    assert_eq!(run(dir.path(), &["fix"]).0, dry);
}

#[test]
fn an_argument_is_borrowed_where_a_shared_borrow_is_expected() {
    let source = "fn take(v: &Vec<i64>) -> i64 { v.len() }\n\nfn main() {\n    let v: Vec<i64> = Vec::new();\n    let _ = take(v);\n}\n";
    let fixed = fix(source);
    assert!(fixed.succeeded, "{}", fixed.stderr);
    assert!(fixed.text.contains("take(&v)"), "{}", fixed.text);
}

#[test]
fn a_change_of_meaning_is_offered_and_not_made() {
    let source = "fn add(v: &mut Vec<i64>) { v.push(1); }\n\nfn main() {\n    let mut v: Vec<i64> = Vec::new();\n    add(v);\n}\n";
    let (applicability, title, text) = the_fix(source);
    assert_eq!((applicability, title), (json!("review"), json!("insert `&mut`")));
    assert!(text.contains("add(&mut v)"), "{text}");
    let fixed = fix(source);
    assert!(!fixed.succeeded);
    assert_eq!((fixed.text.as_str(), fixed.stdout.as_str()), (source, ""));
    assert!(fixed.stderr.contains("1 error left"), "{}", fixed.stderr);
}

#[test]
fn a_binding_that_changes_is_declared_mut() {
    let source = "fn main() {\n    let total = 0;\n    total = total + 1;\n    let _ = total;\n}\n";
    let (applicability, _, text) = the_fix(source);
    assert_eq!(applicability, "review");
    assert!(text.contains("let mut total = 0;"), "{text}");
    assert!(fix(&text).succeeded, "{text}");
}

#[test]
fn a_move_out_of_a_borrow_is_offered_a_clone() {
    let source = "struct P { name: string }\n\nfn name(p: &P) -> string {\n    return p.name;\n}\n\nfn main() {\n    let _ = name(&P { name: \"a\" });\n}\n";
    let (applicability, _, text) = the_fix(source);
    assert_eq!(applicability, "review");
    assert!(text.contains("return p.name.clone();"), "{text}");
}

#[test]
fn the_missing_arms_are_a_placeholder_that_compiles() {
    let source = "enum Light {\n    Red,\n    Amber(i64),\n    Green { since: i64 },\n}\n\nfn wait(light: Light) -> i64 {\n    match light {\n        Light::Red => 1,\n    }\n}\n\nfn main() {\n    let _ = wait(Light::Red);\n}\n";
    let (applicability, _, text) = the_fix(source);
    assert_eq!(applicability, "placeholder");
    assert!(text.contains("\n        Light::Amber(_) => todo(),\n        Light::Green { .. } => todo()"), "{text}");
    assert!(fix(&text).succeeded, "{text}");
    assert_eq!(fix(source).text, source);
}

#[test]
fn a_function_that_does_not_exist_is_created_from_its_call() {
    let source = "fn main() {\n    let size: i64 = measure(\"a\", 2);\n    let _ = size;\n}\n";
    let (applicability, title, text) = the_fix(source);
    assert_eq!((applicability, title), (json!("placeholder"), json!("create the function `measure`")));
    assert!(text.contains(") -> i64 {\n    todo()\n}"), "{text}");
    assert!(fix(&text).succeeded, "{text}");
}

#[test]
fn the_json_names_each_fix_and_what_is_left() {
    let dir = program("fn main() {\n    let _ = io::write(\"hi\");\n    nothing;\n}\n");
    let (stdout, _, succeeded) = run(dir.path(), &["fix", "--json"]);
    assert!(!succeeded);
    let lines: Vec<Value> = stdout.lines().map(|line| serde_json::from_str(line).expect("it is there")).collect();
    let [_, fixed, result] = lines.as_slice() else { panic!("{stdout}") };
    let expected = json!({
        "type": "fixed", "file": "main.paco", "line": 2, "column": 13,
        "code": "PACO-E1001", "title": "import `stdlib::io`",
    });
    assert_eq!(fixed, &expected);
    assert_eq!((&result["ok"], &result["errors"]), (&json!(false), &json!(1)));
}

#[test]
fn a_manifest_is_for_mod_migrate() {
    let dir = program("fn main() {}\n");
    std::fs::write(dir.path().join("paco.mod"), "module = \"a\"\n").expect("it is there");
    let (_, stderr, succeeded) = run(dir.path(), &["fix", "paco.mod"]);
    assert!(!succeeded);
    assert!(stderr.contains("paco mod migrate"), "{stderr}");
}

/// On every conformance program that has diagnostics: what `paco fix` changes can still be
/// parsed.
#[test]
fn the_fixes_of_the_conformance_programs_leave_programs_that_parse() {
    let mut directories = vec![Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/conformance")];
    let mut cases = Vec::new();
    while let Some(directory) = directories.pop() {
        let entries =
            std::fs::read_dir(&directory).expect("it is there").map(|entry| entry.expect("it is there").path());
        directories.extend(entries.filter(|path| path.is_dir()));
        if directory.join("expected.stderr").exists() {
            cases.push(directory);
        }
    }
    let fixed: usize = std::thread::scope(|scope| {
        let workers: Vec<_> = cases
            .chunks(cases.len().div_ceil(8))
            .map(|cases| scope.spawn(|| cases.iter().filter(|case| is_fixed_and_parses(case)).count()))
            .collect();
        workers.into_iter().map(|worker| worker.join().expect("it is there")).sum()
    });
    assert!(fixed >= 3, "{fixed} conformance programs have a mechanical fix");
}

fn is_fixed_and_parses(case: &Path) -> bool {
    let copy = TempDir::new().expect("a directory");
    copy_all(case, copy.path());
    let (stdout, stderr, _) = run(copy.path(), &["fix", "input.paco"]);
    if !stdout.contains("fixed ") && !stderr.contains("fixed ") {
        return false;
    }
    let (_, left, _) = run(copy.path(), &["check", "input.paco"]);
    assert!(!left.contains("error[PACO-E01"), "{}: {stdout}{stderr}{left}", case.display());
    true
}

fn copy_all(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).expect("it is there");
    for entry in std::fs::read_dir(from).expect("it is there").map(|entry| entry.expect("it is there").path()) {
        let to = to.join(entry.file_name().expect("it is there"));
        if entry.is_dir() { copy_all(&entry, &to) } else { std::fs::copy(&entry, to).map(|_| ()).expect("it is there") }
    }
}
