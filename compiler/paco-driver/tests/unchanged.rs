//! `paco check` and `paco build` give the result they already have while
//! nothing they read or wrote changed, and a clean one otherwise (#646). After
//! an edit, `paco check` skips the bodies it had nothing against (#674), and
//! `paco build` the ones of the groups that stay the same (#647).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use twox_hash::xxhash3_128::Hasher;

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
    let is_report = |path: &PathBuf| fs::read(path).is_ok_and(|bytes| bytes.starts_with(b"paco-report"));
    assert!(!project.reports().iter().any(is_report));
}

/// Where a file with the hashes of bodies has the first of them: after its
/// header, its own hash, two more, how many files there are, and the name and the
/// number of bodies of the first one.
const FIRST_BODY: usize = 112;

/// The bytes for each body: its hash, its length, and whether it can be skipped.
const BODY: usize = 32;

impl Project {
    /// The file with the hashes of the bodies that a check can skip.
    fn bodies(&self) -> PathBuf {
        self.find_bodies().expect("a program without errors keeps the bodies")
    }

    fn find_bodies(&self) -> Option<PathBuf> {
        let has_bodies = |path: &PathBuf| fs::read(path).is_ok_and(|bytes| bytes.starts_with(b"paco-bodies"));
        self.reports().into_iter().find(has_bodies)
    }

    /// Changes the file with the hashes of the bodies, as if the cache was wrong.
    fn tamper(&self, change: impl FnOnce(&mut [u8])) {
        let path = self.bodies();
        let mut bytes = fs::read(&path).expect("the file is there");
        change(&mut bytes);
        let hash = Hasher::oneshot(&bytes[32..]);
        bytes[16..32].copy_from_slice(&hash.to_le_bytes());
        fs::write(path, bytes).expect("the file is written");
    }

    /// Whether a check can skip each function of the entry file, in source order.
    fn skippable(&self) -> Vec<bool> {
        let bytes = fs::read(self.bodies()).expect("the file is there");
        let count = usize::from(bytes[FIRST_BODY - 16]);
        bytes[FIRST_BODY..].chunks(BODY).take(count).map(|body| body[24] != 0).collect()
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
    project.tamper(|bytes| bytes[FIRST_BODY + BODY..][..BODY].copy_from_slice(&main));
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

impl Project {
    fn binary(&self) -> PathBuf {
        self.path("main").with_extension(std::env::consts::EXE_EXTENSION)
    }

    fn prints(&self) -> String {
        let output = Command::new(self.binary()).output().expect("the program starts");
        String::from_utf8(output.stdout).expect("it prints text")
    }

    /// Builds with the cache so far and with none, which must say and make the
    /// same. Gives the exit status.
    fn builds_as_clean(&self) -> Option<i32> {
        let kept = self.dir.path().join("kept");
        let build = || {
            let _ = fs::remove_file(self.binary());
            let said = self.run(&["build", "main.paco"], &self.cache, &[]);
            (said, fs::read(self.binary()).ok())
        };
        let incremental = build();
        // At the same path, because a macOS binary has the paths of its objects.
        fs::rename(&self.cache, &kept).expect("the cache is moved");
        let clean = build();
        let _ = fs::remove_dir_all(&self.cache);
        fs::rename(&kept, &self.cache).expect("the cache is moved back");
        assert_eq!(incremental.0, clean.0);
        assert!(incremental.1 == clean.1, "another binary");
        clean.0.2
    }
}

/// `count` functions that `main` prints the result of, one in each line.
fn many(count: usize, body: impl Fn(usize) -> String, more: &str) -> String {
    let functions: String = (0..count).map(|n| format!("fn value_{n}() -> i64 {{\n    {}\n}}\n\n", body(n))).collect();
    let calls: String = (0..count).map(|n| format!("    print(value_{n}());\n")).collect();
    format!("{more}{functions}fn main() {{\n{calls}}}\n")
}

/// Mach-O has the lines of a group in its object, so a build reads it all (#670).
#[cfg(not(target_os = "macos"))]
#[test]
fn a_build_goes_past_the_groups_that_did_not_change() {
    let count = 200;
    let more = "fn keep<T>(value: T) -> Option<T> {\n    Some(value)\n}\n\n";
    let source = |first: &str, others: usize| {
        many(count, |n| if n == 0 { first.to_string() } else { (n + others).to_string() }, more)
    };
    let project = Project::new(&[("main.paco", &source("0", 0))]);
    let build = |environment: &[(&str, &str)]| project.run(&["build", "main.paco"], &project.cache, environment);
    assert_eq!(build(&[]).2, Some(0));

    // Every body is another one each time, and the cache says that of the first
    // only. The others are old where the build took the cache's word for it.
    let edit = |first: &str, others: usize| {
        project.write("main.paco", &source(first, others));
        project.tamper(|bytes| {
            for n in 1..count {
                let text = format!("{{\n    {}\n}}", n + others);
                // The body of `keep` is before them.
                let place = &mut bytes[FIRST_BODY + (n + 1) * BODY..][..24];
                place[..16].copy_from_slice(&Hasher::oneshot(text.as_bytes()).to_le_bytes());
                place[16..].copy_from_slice(&(text.len() as u64).to_le_bytes());
            }
        });
    };
    for (round, first) in [
        "1000",
        // An instance that starts and stops, and code that is outlined.
        "keep(1).unwrap_or(2) + 999",
        "1000",
        "let add = |n: i64| n + 1;\n    add(999)",
        "1000",
    ]
    .iter()
    .enumerate()
    {
        let others = (round + 1) * 1000;
        edit(first, others);
        assert_eq!(build(&[]).2, Some(0));
        let printed = project.prints();
        let printed: Vec<_> = printed.lines().collect();
        assert_eq!(printed[0], "1000");
        let old = (1..count).filter(|n| printed[*n] != (n + others).to_string()).count();
        assert!(old > count / 2, "after `{first}`, only {old} functions come from the last build");
    }

    edit("1001", 9000);
    let verified = build(&[("PACO_CACHE_VERIFY", "1")]);
    assert!(verified.1.contains("another result"), "{verified:?}");
}

/// Edits to one body that change more than its code.
#[test]
fn a_build_after_an_edit_is_a_clean_one() {
    let more = "const SIZE: i64 = 3;\n\nstruct Loud {\n    n: i64,\n\n    fn drop(&mut self) {\n        print(self.n);\n    }\n}\n\n\
                #[derive(Clone, Eq)]\nstruct Mark {\n    label: string,\n    n: i64,\n}\n\n\
                struct Guard<T> {\n    held: T,\n\n    fn drop(&mut self) {\n        print(\"gone\");\n    }\n}\n\n\
                fn risky() -> Result<i64, string> {\n    Ok(1)\n}\n\n\
                fn keep<T>(value: T) -> Option<T> {\n    pass(Some(value))\n}\n\nfn pass<T>(value: T) -> T {\n    value\n}\n\n";
    let source = |body: &str| many(100, |n| if n == 40 { body.to_string() } else { format!("{n} / SIZE") }, more);
    let project = Project::new(&[("main.paco", &source("1"))]);
    assert_eq!(project.builds_as_clean(), Some(0));
    for (body, status) in [
        ("2", 0),
        // Instances that start and stop.
        ("keep(1).unwrap_or(2)", 0),
        ("keep(Loud { n: 1 }).is_some();\n    3", 0),
        ("let guard = Guard { held: 1 };\n    guard.held", 0),
        ("keep(Guard { held: true }).is_some();\n    3", 0),
        ("keep(keep(\"text\")).is_some();\n    4", 0),
        ("4", 0),
        // So many of them that there are more groups.
        (&format!("{}1{}.is_some();\n    4", "keep(".repeat(40), ")".repeat(40)), 0),
        ("5", 0),
        // Code that was outlined.
        ("let task = spawn { SIZE + 1 };\n    task.join().unwrap_or(0)", 0),
        ("let add = |n: i64| n + SIZE;\n    add(1)", 0),
        // More lines, and functions of the standard library.
        ("// one\n    // two\n    let mut all = Vec::new();\n    all.push(5);\n    all.len()", 0),
        ("let mark = Mark { label: \"a\", n: 1 };\n    if mark == mark.clone() { 1 } else { 2 }", 0),
        ("risky();\n    5", 0),
        ("\"text\"", 1),
        ("6", 0),
        ("comptime { 4 * 2 }", 0),
        ("comptime { 5 * 2 }", 0),
        ("7", 0),
    ] {
        project.write("main.paco", &source(body));
        assert_eq!(project.builds_as_clean(), Some(status), "{body}");
        // A program that evaluates code has nothing for the next build.
        let is_kept = !body.contains("comptime") && cfg!(not(target_os = "macos"));
        assert_eq!(project.find_bodies().is_some(), is_kept, "{body}");
    }
    // The tokens are the same, and the code after them is in another place.
    let moved = source("7").replace("fn value_50() -> i64 {", "fn value_50()\n    -> i64\n{");
    project.write("main.paco", &moved);
    assert_eq!(project.builds_as_clean(), Some(0));
    // The next edit doesn't generate these again, unless it finds them gone.
    let objects = fs::read_dir(project.cache.join("objects")).expect("the cache has objects").flatten();
    objects.for_each(|object| fs::remove_file(object.path()).expect("the object is removed"));
    project.write("main.paco", &source("8"));
    assert_eq!(project.builds_as_clean(), Some(0));
    if project.find_bodies().is_some() {
        project.tamper(|bytes| bytes.reverse());
    }
    project.write("main.paco", &source("9"));
    assert_eq!(project.builds_as_clean(), Some(0));
}
