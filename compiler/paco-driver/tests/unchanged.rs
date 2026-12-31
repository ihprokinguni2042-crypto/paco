//! `paco check` and `paco build` give the result they already have while
//! nothing they read or wrote changed, and a clean one otherwise (#646).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

struct Project {
    dir: tempfile::TempDir,
    cache: PathBuf,
}

/// What a command printed, on both streams, and its exit status.
type Said = (String, String, Option<i32>);

impl Project {
    fn new(files: &[(&str, &str)]) -> Self {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let cache = dir.path().join("cache");
        let project = Self { dir, cache };
        files.iter().for_each(|(name, text)| project.write(name, text));
        project
    }

    fn path(&self, name: &str) -> PathBuf {
        self.dir.path().join("project").join(name)
    }

    fn write(&self, name: &str, text: &str) {
        let path = self.path(name);
        fs::create_dir_all(path.parent().expect("a file is in a directory")).expect("the directory is made");
        fs::write(path, text).expect("the file is written");
    }

    fn run(&self, args: &[&str], cache: &Path, environment: &[(&str, &str)]) -> Said {
        let mut command = Command::new(env!("CARGO_BIN_EXE_paco"));
        command.current_dir(self.path("")).args(args).env("PACO_CACHE", cache).envs(environment.iter().copied());
        let output = command.output().expect("paco should start");
        let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).into_owned();
        (text(&output.stdout), text(&output.stderr), output.status.code())
    }

    /// Runs `args` with the cache so far and with none, which must say the same.
    fn same_as_clean(&self, args: &[&str]) -> Said {
        let said = self.run(args, &self.cache, &[]);
        let clean = self.run(args, &self.dir.path().join("empty"), &[]);
        let _ = fs::remove_dir_all(self.dir.path().join("empty"));
        assert_eq!(said, clean, "{args:?}");
        said
    }

    fn reports(&self) -> Vec<PathBuf> {
        let entries = fs::read_dir(self.cache.join("index")).into_iter().flatten().flatten();
        entries.map(|entry| entry.path()).collect()
    }

    /// Changes a word in every result of the cache, so that what comes from
    /// there can be told from new work.
    fn mark(&self, from: &str, to: &str) {
        for path in self.reports() {
            let text = fs::read_to_string(&path).expect("a report is text");
            assert!(text.contains(from), "{text}");
            fs::write(&path, text.replace(from, to)).expect("the report is written");
        }
    }
}

const WARNS: &str = "fn risky() -> Result<i64, string> { Ok(1) }\n\nfn main() {\n    risky();\n}\n";
const WRONG: &str = "fn main() {\n    let wrong_name: string = 1;\n}\n";

#[test]
fn check_says_the_same_again_without_the_work() {
    for (source, word, status) in [(WARNS, "PACO-L0007", 0), (WRONG, "PACO-E0302", 1)] {
        for args in [&["check", "main.paco"][..], &["check", "--json", "main.paco"]] {
            let project = Project::new(&[("main.paco", source)]);
            let first = project.same_as_clean(args);
            assert_eq!(first.2, Some(status), "{first:?}");
            assert_eq!(project.same_as_clean(args), first);
            assert_eq!(project.reports().len(), 1);

            project.mark(word, "MARKED");
            let marked = project.run(args, &project.cache, &[]);
            assert!((marked.0 + &marked.1).contains("MARKED"), "the work was done again");
            let verified = project.run(args, &project.cache, &[("PACO_CACHE_VERIFY", "1")]);
            assert!((verified.0 + &verified.1).contains("another result"), "a wrong result was not found");
            let uncached = project.run(&[args, &["--no-cache"]].concat(), &project.cache, &[]);
            assert_eq!(uncached, first);
        }
    }
}

#[test]
fn options_have_their_own_results() {
    let project = Project::new(&[("main.paco", WARNS)]);
    let check = ["check", "main.paco"];
    assert_eq!(project.same_as_clean(&check).2, Some(0));
    assert_eq!(project.same_as_clean(&["check", "main.paco", "--deny-warnings"]).2, Some(1));
    project.same_as_clean(&["check", "--json", "main.paco"]);
    assert_eq!(project.same_as_clean(&check).2, Some(0));
}

#[test]
fn every_file_that_was_read_counts() {
    let manifest = "module example.com/app\n";
    let project = Project::new(&[
        ("main.paco", "use helper;\n\nfn main() {\n    print(helper::value());\n}\n"),
        ("helper.paco", "use deep;\n\npub fn value() -> i64 {\n    deep::value()\n}\n"),
        ("deep.paco", "pub fn value() -> i64 {\n    1\n}\n"),
    ]);
    let check = |status| {
        for args in [&["check", "main.paco"][..], &["build", "main.paco"]] {
            for _ in 0..2 {
                let said = project.same_as_clean(args);
                assert_eq!(said.2, Some(status), "{said:?}");
            }
        }
    };
    check(0);
    project.write("deep.paco", "pub fn value() -> string {\n    \"text\"\n}\n");
    check(1);
    project.write("deep.paco", "pub fn value() -> i64 {\n    2\n}\n");
    check(0);
    fs::remove_file(project.path("deep.paco")).expect("the file is removed");
    check(1);
    project.write("deep.paco", "pub fn value() -> i64 {\n    3\n}\n");
    check(0);

    // A `paco.mod` that appears above the program makes it part of a project.
    let above = project.dir.path().join("paco.mod");
    fs::write(&above, "this is no manifest").expect("the manifest is written");
    check(1);
    fs::remove_file(&above).expect("the manifest is removed");
    check(0);

    // Next to it, it also makes the files around it one module.
    project.write("paco.mod", manifest);
    check(project.same_as_clean(&["check", "main.paco"]).2.expect("no signal"));
    project.write("paco.mod", "module example.com/app\n\npaco >= 99.0.0\n");
    check(1);
}

#[test]
fn an_unchanged_build_leaves_the_binary() {
    let project = Project::new(&[("main.paco", "fn main() {\n    print(41);\n}\n")]);
    let build = |args: &[&str]| {
        let said = project.run(&[&["build", "main.paco"], args].concat(), &project.cache, &[]);
        assert_eq!(said.2, Some(0), "{said:?}");
    };
    let binary = project.path("main").with_extension(std::env::consts::EXE_EXTENSION);
    let written = || fs::metadata(&binary).and_then(|metadata| metadata.modified()).expect("there is a binary");
    let prints = || String::from_utf8(Command::new(&binary).output().expect("it runs").stdout).expect("text");

    build(&[]);
    let (first, contents) = (written(), fs::read(&binary).expect("there is a binary"));
    build(&[]);
    assert_eq!(written(), first, "nothing changed, and it linked again");

    // A binary that is gone, damaged or of other options is made again.
    fs::remove_file(&binary).expect("the binary is removed");
    build(&[]);
    assert_eq!(fs::read(&binary).expect("there is a binary"), contents);
    build(&["--release", "--backend", "cranelift"]);
    assert_ne!(fs::read(&binary).expect("there is a binary"), contents);
    build(&[]);
    assert_eq!(fs::read(&binary).expect("there is a binary"), contents);

    project.write("main.paco", "fn main() {\n    print(42);\n}\n");
    build(&[]);
    assert_eq!(prints(), "42\n");
}

/// The files that a linker finds aren't known, so such a build has no report.
#[test]
fn a_build_with_libraries_always_links() {
    let project = Project::new(&[("main.paco", "fn main() {\n    print(41);\n}\n")]);
    let said = project.run(&["build", "main.paco", "-L", "."], &project.cache, &[]);
    assert_eq!(said.2, Some(0), "{said:?}");
    assert!(project.reports().is_empty());
}
