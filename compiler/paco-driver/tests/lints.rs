use std::fs;
use std::path::Path;
use std::process::{Command, Output};

const DISCARDS: &str =
    "fn risky() -> Result<i64, string> { Ok(1) }\n\nfn main() {\n    risky();\n    print(\"ran\");\n}\n";

fn paco(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_paco"))
        .args(args)
        .current_dir(dir)
        .env("PACO_CACHE", dir.join("cache"))
        .output()
        .expect("paco should start")
}

fn stderr(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

#[test]
fn deny_warnings_fails_each_command_that_compiles() {
    let root = tempfile::tempdir().unwrap();
    let dir = root.path();
    fs::write(dir.join("main.paco"), DISCARDS).unwrap();
    fs::write(
        dir.join("warns_test.paco"),
        "fn risky() -> Result<i64, string> { Ok(1) }\n\n#[test]\nfn a() { risky(); }\n",
    )
    .unwrap();

    // The cached build of the plain run must not answer the strict one.
    let plain = paco(dir, &["run", "main.paco"]);
    assert!(plain.status.success(), "{}", stderr(&plain));
    assert_eq!(plain.stdout, b"ran\n");
    assert!(stderr(&plain).contains("PACO-L0007"), "{}", stderr(&plain));

    for args in [&["check", "main.paco"][..], &["build", "main.paco"], &["run", "main.paco"], &["test"]] {
        let strict: Vec<&str> = args.iter().copied().chain(["--deny-warnings"]).collect();
        let output = paco(dir, &strict);
        assert_eq!(output.status.code(), Some(1), "{strict:?}: {}", stderr(&output));
        assert!(output.stdout.is_empty(), "{strict:?} ran the program");
        assert!(stderr(&output).contains("PACO-L0007"), "{strict:?}: {}", stderr(&output));
    }
    assert!(!dir.join("main").with_extension(std::env::consts::EXE_EXTENSION).exists(), "a binary was written");
    assert!(paco(dir, &["test"]).status.success());
}

#[test]
fn json_names_the_lint() {
    let root = tempfile::tempdir().unwrap();
    fs::write(root.path().join("main.paco"), DISCARDS).unwrap();
    let output = paco(root.path(), &["check", "main.paco", "--json", "--deny-warnings"]);
    let stdout = String::from_utf8(output.stdout).unwrap();
    let lines: Vec<serde_json::Value> = stdout.lines().map(|line| serde_json::from_str(line).unwrap()).collect();
    assert_eq!(lines[1]["lint"], "unhandled_result");
    assert_eq!(lines.last().unwrap()["ok"], false);
    assert_eq!(lines.last().unwrap()["warnings"], 1);
}

/// A module that a program imports has its own project to fix its lints in.
#[test]
fn a_projects_own_modules_are_linted_and_the_standard_library_has_no_warning() {
    let root = tempfile::tempdir().unwrap();
    fs::write(
        root.path().join("other.paco"),
        "pub fn risky() -> Result<i64, string> { Ok(1) }\n\npub fn lose() { risky(); }\n",
    )
    .unwrap();
    fs::write(root.path().join("main.paco"), "use other;\n\nfn main() { other::lose(); }\n").unwrap();
    let output = paco(root.path(), &["check", "main.paco"]);
    assert_eq!(stderr(&output).matches("PACO-L0007").count(), 1, "{}", stderr(&output));

    let stdlib = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../stdlib");
    for dir in [stdlib.clone(), stdlib.join("core")] {
        for entry in fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.extension().is_some_and(|extension| extension == "paco") {
                let output = paco(root.path(), &["check", "--deny-warnings", path.to_str().unwrap()]);
                assert!(output.status.success(), "{}: {}", path.display(), stderr(&output));
            }
        }
    }
}

const UNFINISHED: &str = "fn twice(n: i64) -> i64 {\n    let word = \"two\";\n    todo(\"multiply\")\n}\n\n\
                          fn main() {\n    print(twice(2));\n}\n";

#[test]
fn a_todo_warns_with_the_type_and_the_names_that_fit() {
    let root = tempfile::tempdir().unwrap();
    fs::write(root.path().join("main.paco"), UNFINISHED).unwrap();
    let output = paco(root.path(), &["check", "main.paco", "--json"]);
    assert!(output.status.success());
    let stdout = String::from_utf8(output.stdout).unwrap();
    let found: serde_json::Value = serde_json::from_str(stdout.lines().nth(1).unwrap()).unwrap();
    assert_eq!((&found["code"], &found["severity"]), (&"PACO-L0004".into(), &"warning".into()));
    assert_eq!((&found["expected_type"], &found["todo_message"]), (&"i64".into(), &"multiply".into()));
    assert_eq!(found["notes"], serde_json::json!(["expected type: i64", "in scope: n: i64, word: string"]));
    assert!(found["lint"].is_null(), "an allow could hide it");
}

#[test]
fn a_program_with_a_todo_runs_but_is_not_released() {
    let root = tempfile::tempdir().unwrap();
    let dir = root.path();
    fs::write(dir.join("main.paco"), UNFINISHED).unwrap();
    fs::write(dir.join("a_test.paco"), "#[test]\nfn later() {\n    todo();\n}\n").unwrap();

    let run = paco(dir, &["run", "main.paco"]);
    assert_eq!(run.status.code(), Some(101));
    assert!(stderr(&run).contains("panic at main.paco:3:5: not implemented: multiply"), "{}", stderr(&run));

    let tested = paco(dir, &["test"]);
    assert_eq!(tested.status.code(), Some(1));
    let shown = String::from_utf8_lossy(&tested.stdout).into_owned() + &stderr(&tested);
    assert!(shown.contains("not implemented"), "{shown}");

    let release = paco(dir, &["build", "main.paco", "--release"]);
    assert_eq!(release.status.code(), Some(1));
    assert!(stderr(&release).contains("PACO-E1011"), "{}", stderr(&release));
    assert!(!dir.join("main").with_extension(std::env::consts::EXE_EXTENSION).exists(), "a binary was written");
}

/// Where a value of any type is not enough: the operand of an operator, an
/// index, a condition.
const POSITIONS: [&str; 14] = [
    "print(1 + todo());",
    "print(todo() + 1);",
    "let n = todo() + todo(); print(n * 2);",
    "print(-todo());",
    "print(\"a\" + todo());",
    "print(3 < todo());",
    "print(yes && todo());",
    "if !todo() { print(1); }",
    "while todo() {}",
    "print(some[todo()]);",
    "let mut n = 1; n += todo(); print(n);",
    "let pair: (i64, string) = (todo(), \"a\"); let (n, _) = pair; print(n);",
    "match todo() { _ => print(1) }",
    "match Some(1) { Some(_) if todo() => print(1), _ => print(2) }",
];

#[test]
fn a_todo_panics_wherever_it_is() {
    let root = tempfile::tempdir().unwrap();
    let mut program =
        String::from("use stdlib::env;\n\nfn main() {\n    let yes = true;\n    let some: [i64; 2] = [1, 2];\n");
    program += "    let which = env::args();\n";
    for (n, code) in POSITIONS.iter().enumerate() {
        program += &format!("    if which[1] == \"{n}\" {{ {code} }}\n");
    }
    fs::write(root.path().join("main.paco"), program + "}\n").unwrap();
    for (n, code) in POSITIONS.iter().enumerate() {
        let run = paco(root.path(), &["run", "main.paco", "--", &n.to_string()]);
        let place = format!("panic at main.paco:{}:", n + 7);
        let told = stderr(&run);
        assert_eq!(run.status.code(), Some(101), "{code}: {told}");
        assert!(told.contains(&place) && told.contains(": not implemented\n"), "{code}: {told}");
        assert!(run.stdout.is_empty(), "{code}");
    }
}

#[test]
fn a_program_may_have_its_own_todo() {
    let root = tempfile::tempdir().unwrap();
    fs::write(root.path().join("main.paco"), "fn todo(n: i64) -> i64 { n }\n\nfn main() {\n    print(todo(4));\n}\n")
        .unwrap();
    let run = paco(root.path(), &["run", "main.paco", "--deny-warnings"]);
    assert_eq!((run.status.code(), run.stdout.as_slice()), (Some(0), &b"4\n"[..]), "{}", stderr(&run));
}
