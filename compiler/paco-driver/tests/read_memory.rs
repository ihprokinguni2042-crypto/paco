use std::process::Command;

const SOURCE: &str = r#"
module main;

use stdlib::env;
use stdlib::fs;
use stdlib::io;
use stdlib::string;

fn main() {
    let args = env::args();
    let path = args[1].clone();
    let length = if args[2] == "text" {
        io::read_file(&path).unwrap().len()
    } else {
        fs::read(&path).unwrap().len()
    };
    print(length);
    // Its size is 0, and it has text.
    for line in io::read_file(&"/proc/self/status").unwrap().lines() {
        if line.starts_with(&"VmHWM:") {
            print(line);
        }
    }
}
"#;

/// The peak is the file, the program and little more: no second copy.
#[test]
fn reading_a_file_needs_its_size_in_memory_once() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("main.paco");
    std::fs::write(&source, SOURCE).unwrap();
    let build = Command::new(env!("CARGO_BIN_EXE_paco")).arg("build").arg(&source).output().unwrap();
    assert!(build.status.success(), "{}", String::from_utf8_lossy(&build.stderr));
    let (large, empty) = (dir.path().join("large"), dir.path().join("empty"));
    let size = 64 << 20;
    std::fs::write(&large, vec![b'a'; size]).unwrap();
    std::fs::write(&empty, "").unwrap();
    for kind in ["text", "bytes"] {
        for (file, expected) in [(&large, size), (&empty, 0)] {
            let run = Command::new(source.with_extension("")).arg(file).arg(kind).output().unwrap();
            assert!(run.status.success(), "{kind}: {}", String::from_utf8_lossy(&run.stderr));
            let output = String::from_utf8(run.stdout).unwrap();
            let mut words = output.split_whitespace();
            assert_eq!(words.next(), Some(expected.to_string().as_str()), "{kind}");
            let peak: usize = words.nth(1).and_then(|kib| kib.parse().ok()).expect("VmHWM in KiB");
            assert!(peak * 1024 < expected + (32 << 20), "{kind}: a peak of {peak} KiB for {expected} bytes");
        }
    }
}
