use std::path::Path;
use std::process::{Command, Output};

const SOURCE: &str = r#"
use stdlib::io;
use stdlib::string;

fn threads() {
    for line in io::read_file(&"/proc/self/status").unwrap().lines() {
        if line.starts_with(&"Threads:") {
            print(line.split(&":").skip(1).next().unwrap().trim());
        }
    }
}

fn one() -> i64 { 1 }

fn main() {
    BODY
}
"#;

fn run(dir: &Path, body: &str) -> Output {
    let source = dir.join("main.paco");
    std::fs::write(&source, SOURCE.replace("BODY", body)).expect("a writable directory");
    let build = Command::new(env!("CARGO_BIN_EXE_paco")).arg("build").arg(&source).output().expect("paco runs");
    assert!(build.status.success(), "{}", String::from_utf8_lossy(&build.stderr));
    Command::new(source.with_extension("")).output().expect("the program runs")
}

/// The workers and the thread for I/O start with the first task.
#[test]
fn a_program_without_tasks_has_one_thread() {
    let dir = tempfile::tempdir().unwrap();
    let output = run(dir.path(), "threads(); let h = spawn one(); print(h.join().unwrap_or(0)); threads();");
    let text = String::from_utf8(output.stdout).unwrap();
    let lines: Vec<i64> = text.lines().map(|line| line.parse().unwrap()).collect();
    assert!(matches!(lines[..], [1, 1, after] if after >= 3), "{text}");
}

#[test]
fn a_panic_before_the_first_task_exits_with_101() {
    let dir = tempfile::tempdir().unwrap();
    let output = run(dir.path(), "panic(\"early\");");
    assert_eq!(output.status.code(), Some(101), "{}", String::from_utf8_lossy(&output.stderr));
}
