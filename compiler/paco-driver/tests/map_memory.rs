use std::process::Command;

const SOURCE: &str = r#"
use stdlib::io;
use stdlib::string;

fn main() {
    let mut map: Map<i64, i64> = Map::new();
    let mut set: Set<i64> = Set::new();
    for key in 0..1000000 {
        map.insert(key, key);
        map.remove(&key);
        set.insert(key);
        set.remove(&key);
    }
    print(map.len() + set.len());
    for line in io::read_file(&"/proc/self/status").unwrap().lines() {
        if line.starts_with(&"VmHWM:") {
            print(line);
        }
    }
}
"#;

/// The slots that `remove` leaves behind don't make the table grow (#713).
#[test]
fn a_map_that_gains_and_loses_entries_stays_small() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("main.paco");
    std::fs::write(&source, SOURCE).unwrap();
    let build = Command::new(env!("CARGO_BIN_EXE_paco")).arg("build").arg(&source).output().unwrap();
    assert!(build.status.success(), "{}", String::from_utf8_lossy(&build.stderr));
    let run = Command::new(source.with_extension("")).output().unwrap();
    let output = String::from_utf8(run.stdout).unwrap();
    let words: Vec<&str> = output.split_whitespace().collect();
    assert_eq!(words.first(), Some(&"0"), "{}", String::from_utf8_lossy(&run.stderr));
    let peak: usize = words.get(2).and_then(|kib| kib.parse().ok()).expect("VmHWM in KiB");
    assert!(peak < 24 * 1024, "a peak of {peak} KiB for tables that never hold more than one entry");
}
