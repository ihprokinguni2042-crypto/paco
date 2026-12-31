//! `paco check` and `paco build` give the result they already have while
//! nothing they read or wrote changed, and a clean one otherwise (#646). After
//! an edit, `paco check` skips the bodies it had nothing against (#674).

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
            // The other file has the hashes of the bodies.
            let Ok(text) = fs::read_to_string(&path) else { continue };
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
            assert_eq!(project.reports().len(), if status == 0 { 2 } else { 1 });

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

/// Where a file with the hashes of bodies has the first of them: after its
/// header, two hashes, and the name and the number of bodies of the first file.
const FIRST_BODY: usize = 80;

/// The bytes for each body, its hash and then its length.
const BODY: usize = 32;

impl Project {
    /// The file with the hashes of the bodies that a check can skip.
    fn bodies(&self) -> PathBuf {
        let has_bodies = |path: &PathBuf| fs::read(path).is_ok_and(|bytes| bytes.starts_with(b"paco-bodies"));
        self.reports().into_iter().find(has_bodies).expect("a check without errors keeps the bodies")
    }

    /// Whether a check can skip each function of the entry file, in source order.
    fn skippable(&self) -> Vec<bool> {
        let bytes = fs::read(self.bodies()).expect("the file is there");
        let count = usize::from(bytes[FIRST_BODY - 16]);
        bytes[FIRST_BODY..].chunks(BODY).take(count).map(|body| body[..16] != [0; 16]).collect()
    }
}

#[test]
fn a_check_skips_the_bodies_that_did_not_change() {
    let source = |result: &str, value: &str| {
        format!(
            "fn risky() -> {result} {{\n    {value}\n}}\n\nfn main() {{\n    risky();\n}}\n\nfn last() {{\n    print(1);\n}}\n"
        )
    };
    let project = Project::new(&[("main.paco", &source("i64", "1"))]);
    let check = ["check", "main.paco"];
    assert_eq!(project.same_as_clean(&check).2, Some(0));
    assert_eq!(project.skippable(), [true, true, true]);
    let main = fs::read(project.bodies()).expect("the file is there")[FIRST_BODY + BODY..][..BODY].to_vec();

    // The same `main` ignores a result here, so it is checked each time.
    let warns = source("Result<i64, string>", "Ok(1)");
    project.write("main.paco", &warns);
    assert!(project.same_as_clean(&check).1.contains("PACO-L0007"));
    assert_eq!(project.skippable(), [true, false, true]);
    project.write("main.paco", &warns.replace("print(1)", "print(2)"));
    assert!(project.same_as_clean(&check).1.contains("PACO-L0007"));

    // With a hash for it the warning is gone, which shows that it was skipped.
    let mut bytes = fs::read(project.bodies()).expect("the file is there");
    bytes[FIRST_BODY + BODY..][..BODY].copy_from_slice(&main);
    fs::write(project.bodies(), bytes).expect("the file is written");
    project.write("main.paco", &warns.replace("print(1)", "print(3)"));
    let verified = project.run(&check, &project.cache, &[("PACO_CACHE_VERIFY", "1")]);
    assert!(verified.1.contains("another result"), "{verified:?}");
    project.write("main.paco", &warns.replace("print(1)", "print(4)"));
    assert_eq!(project.run(&check, &project.cache, &[]).1, "");
}

/// Each pair is a program without errors, and an edit to one body that changes
/// what a clean check says about another.
#[test]
fn an_edit_that_reaches_another_body_is_seen_there() {
    let crosses = "fn relay<T>(v: T) {\n    BODY\n}\n\nfn middle<U>(v: U) {\n    relay(Some(v));\n}\n\nfn main() {\n    middle(Rc::new(1));\n}\n\nfn take<T>(v: T) {\n    print(\"taken\");\n}\n";
    let limit = "struct Grid<const R: int> {\n    data: []i64,\n\n    fn zeros() -> Self {\n        Grid { data: slice_of_zeros<i64>(R) }\n    }\n}\n\n#[instantiation_limit(2)]\nfn rows<const R: int>(t: &Grid<R>) -> i64 {\n    R\n}\n\nfn one() -> i64 {\n    rows(&Grid<1>::zeros()) + rows(&Grid<2>::zeros())\n}\n\nfn main() {\n    BODY\n}\n";
    let emulated =
        "fn first(x: f16) -> f16 {\n    BODY\n}\n\nfn second(x: f16) -> f16 {\n    x + x\n}\n\nfn main() {}\n";
    let moved =
        "struct Area {\n    name: string,\n\n    fn title(self) -> string {\n        BODY\n    }\n}\n\nfn main() {}\n";
    let allowed = "fn risky() -> Result<i64, string> {\n    Ok(1)\n}\n\n#[allow(unhandled_result)]\nmethods i64 {\n    fn quiet(&self) {\n        BODY\n    }\n}\n\nfn main() {}\n";
    let lends = "struct Walk {\n    all: &[]string,\n    own: string,\n\n    fn next(&mut self) -> Option<&string> {\n        BODY\n    }\n}\n\nfn two(all: &[]string) {\n    let mut walk = Walk { all: all, own: \"own\" };\n    let first = walk.next();\n    let second = walk.next();\n    print(first.is_some() && second.is_some());\n}\n\nfn main() {}\n";
    for (program, before, after, code) in [
        (crosses, "take(v);", "let _ = spawn take(v);", "PACO-E0505"),
        (limit, "print(one())", "print(one() + rows(&Grid<3>::zeros()))", "PACO-E0337"),
        (emulated, "x + x", "x", "main.paco:6:5"),
        (moved, "self.name", "\"title\"", "PACO-L0008"),
        (allowed, "risky();", "print(1);", "PACO-L0011"),
        (lends, "Some(&self.all[0])", "Some(&self.own)", "PACO-E0"),
    ] {
        let project = Project::new(&[("main.paco", &program.replace("BODY", before))]);
        let check = ["check", "main.paco"];
        let first = project.same_as_clean(&check);
        assert_eq!(first.2, Some(0), "{first:?}");
        for (body, codes) in [(after, true), (before, false), (after, true)] {
            project.write("main.paco", &program.replace("BODY", body));
            let said = project.same_as_clean(&check);
            assert!(!codes || said.1.contains(code), "{said:?}");
            // The report of a program that was checked before would answer.
            project.write("main.paco", &format!("{}\n", program.replace("BODY", body)));
            project.same_as_clean(&check);
        }
    }
}

/// The lexer goes past a body it knows, so an edit that makes the text after it
/// mean something else can't have it do that.
#[test]
fn a_broken_edit_says_what_a_clean_check_does() {
    let source = |first: &str| {
        format!(
            "fn first() {{\n    {first}\n}}\n\nfn second() {{\n    print(\"two\");\n}}\n\nfn main() {{\n    second();\n}}\n"
        )
    };
    let project = Project::new(&[("main.paco", &source("print(1);"))]);
    let check = ["check", "main.paco"];
    assert_eq!(project.same_as_clean(&check).2, Some(0));
    for (edit, code) in [
        ("print(\"one);", 1),
        ("/* print(1);", 1),
        ("print(1); }", 1),
        ("if true { print(1);", 1),
        ("print(1;", 1),
        ("let f = fn", 1),
        ("}\nfn third() { print(3);", 0),
        ("}\n#[allow(unhandled_result)]\nfn third() { print(3);", 0),
        ("print(1);\n    /// Nothing to document.", 1),
        ("print(2);", 0),
    ] {
        project.write("main.paco", &source(edit));
        let said = project.same_as_clean(&check);
        assert_eq!(said.2, Some(code), "{edit}: {said:?}");
    }
    // The errors took nothing out of the cache.
    assert_eq!(project.skippable(), [true, true, true]);
}

/// The functions of the standard library that derive run in the check.
#[test]
fn a_program_that_derives_has_the_bodies_it_needs() {
    let program = "#[derive(Eq, Clone, Display)]\nstruct Point {\n    x: i64,\n}\n\nfn main() {\n    let p = Point { x: BODY };\n    print(p == p.clone());\n}\n";
    let project = Project::new(&[("main.paco", &program.replace("BODY", "1"))]);
    for body in ["1", "2", "3"] {
        project.write("main.paco", &program.replace("BODY", body));
        assert_eq!(project.same_as_clean(&["check", "main.paco"]).2, Some(0));
    }
}

/// The parser reads a trait's default in the trait, where it takes no body that
/// is one token.
#[test]
fn the_default_of_a_trait_is_read_each_time() {
    let program = "trait Named {\n    fn name(&self) -> i64 {\n        1\n    }\n}\n\nmethods i64: Named {}\n\nfn main() {\n    print(BODY.name());\n}\n";
    let project = Project::new(&[("main.paco", &program.replace("BODY", "1"))]);
    for body in ["1", "2"] {
        project.write("main.paco", &program.replace("BODY", body));
        assert_eq!(project.same_as_clean(&["check", "main.paco"]).2, Some(0));
        assert_eq!(project.skippable(), [false, true]);
    }
}

/// What a check goes on to run or lower needs every body.
#[test]
fn a_program_that_runs_in_the_check_has_every_body() {
    let program = "fn twice(n: i64) -> i64 {\n    n * 2\n}\n\nfn main() {\n    let n = comptime { twice(BODY) };\n    print(n);\n}\n";
    let project = Project::new(&[("main.paco", &program.replace("BODY", "1"))]);
    let check = ["check", "main.paco"];
    for body in ["1", "2", "1 / 0"] {
        project.write("main.paco", &program.replace("BODY", body));
        project.same_as_clean(&check);
    }
    // Without the `comptime`, and then with it again.
    project.write("main.paco", &program.replace("comptime { twice(BODY) }", "twice(1)"));
    assert_eq!(project.same_as_clean(&check).2, Some(0));
    project.write("main.paco", &program.replace("BODY", "4"));
    assert_eq!(project.same_as_clean(&check).2, Some(0));
}
