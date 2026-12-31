use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, SystemTime};

use paco_driver::cache::{Cache, Policy, cache_dir};
use paco_driver::{BackendChoice, build_cached, build_test_binary, link_count};

fn env(vars: &[(&str, &str)]) -> impl Fn(&str) -> Option<OsString> {
    let vars: Vec<(String, String)> = vars.iter().map(|(name, value)| (name.to_string(), value.to_string())).collect();
    move |name| vars.iter().find(|(var, _)| var == name).map(|(_, value)| OsString::from(value))
}

#[test]
fn the_cache_directory_comes_from_paco_cache_then_xdg_then_home() {
    let all = [("PACO_CACHE", "/p"), ("XDG_CACHE_HOME", "/x"), ("HOME", "/h")];
    assert_eq!(cache_dir(env(&all)), Some(PathBuf::from("/p")));
    assert_eq!(cache_dir(env(&all[1..])), Some(PathBuf::from("/x/paco")));
    assert_eq!(cache_dir(env(&all[2..])), Some(PathBuf::from("/h/.cache/paco")));
    assert_eq!(cache_dir(env(&[("PACO_CACHE", ""), ("HOME", "/h")])), Some(PathBuf::from("/h/.cache/paco")));
    assert_eq!(cache_dir(env(&[])), None);
}

#[test]
fn an_unusable_cache_directory_falls_back_to_a_temporary_one() {
    let blocker = tempfile::NamedTempFile::new().unwrap();
    let cache = Cache::open(Some(blocker.path().join("cache")), Policy::default());
    assert!(cache.is_temporary());
    let root = cache.root().to_path_buf();
    assert!(root.is_dir());
    drop(cache);
    assert!(!root.exists());
}

struct Project {
    dir: tempfile::TempDir,
}

impl Project {
    fn new(files: &[(&str, &str)]) -> Self {
        let dir = tempfile::tempdir().expect("temp dir should be creatable");
        for (name, source) in files {
            fs::write(dir.path().join(name), source).expect("test source should be writable");
        }
        Self { dir }
    }

    fn path(&self, name: &str) -> PathBuf {
        self.dir.path().join(name)
    }
}

const MAIN: &str = "use helper;\n\nfn main() {\n    print(helper::value());\n}\n";

fn helper(value: i64) -> String {
    format!("pub fn value() -> i64 {{\n    {value}\n}}\n")
}

fn run(binary: &Path) -> String {
    String::from_utf8(Command::new(binary).output().expect("compiled binary should run").stdout)
        .expect("program output should be UTF-8")
}

fn fresh_cache(policy: Policy) -> (tempfile::TempDir, Cache) {
    let dir = tempfile::tempdir().expect("temp dir should be creatable");
    let cache = Cache::open(Some(dir.path().join("cache")), policy);
    (dir, cache)
}

/// The manifests of the binaries. What a build keeps of the bodies is there too.
fn manifests(cache: &Cache) -> Vec<PathBuf> {
    let is_manifest = |path: &PathBuf| fs::read(path).is_ok_and(|bytes| !bytes.starts_with(b"paco-bodies"));
    let paths = fs::read_dir(cache.root().join("index")).into_iter().flatten().flatten().map(|entry| entry.path());
    paths.filter(is_manifest).collect()
}

#[test]
fn the_manifest_lists_every_module_and_prelude_file_the_build_read() {
    let project = Project::new(&[("main.paco", MAIN), ("helper.paco", &helper(7))]);
    let (_dir, cache) = fresh_cache(Policy::default());
    let entry = build_cached(&project.path("main.paco"), &cache, "test").unwrap();
    assert_eq!(run(&entry.binary), "7\n");

    let manifests = manifests(&cache);
    assert_eq!(manifests.len(), 1);
    let manifest = fs::read_to_string(&manifests[0]).unwrap();
    let canonical = |name: &str| fs::canonicalize(project.path(name)).unwrap().display().to_string();
    assert!(manifest.contains(&canonical("main.paco")), "{manifest}");
    assert!(manifest.contains(&canonical("helper.paco")), "{manifest}");
    let std_core_sep =
        format!("{}stdlib{}core{}", std::path::MAIN_SEPARATOR, std::path::MAIN_SEPARATOR, std::path::MAIN_SEPARATOR);
    assert!(manifest.lines().any(|line| line.contains(&std_core_sep) && line.ends_with(".paco")), "{manifest}");
    assert_eq!(fs::read_dir(cache.root().join("tmp")).unwrap().count(), 0, "no staged files are left behind");
}

#[test]
fn an_unchanged_program_is_not_recompiled() {
    let project = Project::new(&[("main.paco", MAIN), ("helper.paco", &helper(1))]);
    let (_dir, cache) = fresh_cache(Policy::default());
    let links = link_count();
    let first = build_cached(&project.path("main.paco"), &cache, "test").unwrap();
    let second = build_cached(&project.path("main.paco"), &cache, "test").unwrap();
    assert_eq!(link_count() - links, 1);
    assert_eq!(first.binary, second.binary);
    assert_eq!(run(&second.binary), "1\n");
}

#[test]
fn editing_an_imported_module_invalidates_the_entry() {
    let project = Project::new(&[("main.paco", MAIN), ("helper.paco", &helper(1))]);
    let (_dir, cache) = fresh_cache(Policy::default());
    let links = link_count();
    build_cached(&project.path("main.paco"), &cache, "test").unwrap();
    fs::write(project.path("helper.paco"), helper(2)).unwrap();
    let edited = build_cached(&project.path("main.paco"), &cache, "test").unwrap();
    assert_eq!(link_count() - links, 2);
    assert_eq!(run(&edited.binary), "2\n");
}

#[test]
fn adding_a_file_to_a_projects_root_module_invalidates_the_entry() {
    let project = Project::new(&[("paco.mod", "module = \"app\"\n"), ("main.paco", "fn main() {\n    print(1)\n}\n")]);
    let (_dir, cache) = fresh_cache(Policy::default());
    let links = link_count();
    build_cached(&project.path("main.paco"), &cache, "test").unwrap();
    fs::write(project.path("extra.paco"), "fn extra() -> i64 {\n    2\n}\n").unwrap();
    build_cached(&project.path("main.paco"), &cache, "test").unwrap();
    assert_eq!(link_count() - links, 2);
}

const LIBRARY_MAIN: &str = "use example.com/team/lib;\n\nfn main() {\n    print(lib::version());\n}\n";

fn library_manifest(path: &str) -> String {
    format!("module = \"app\"\n\n[dependencies]\n\"example.com/team/lib\" = {{ path = \"{path}\" }}\n")
}

const COUNTER_TEST: &str = "module counter;\n\n#[test]\nfn counts() {\n    if value() != 1 {\n        panic(\"changed\");\n    }\n}\n\n#[test]\nfn other() {}\n\n#[bench]\nfn speed(bencher: &mut Bencher) {\n    bencher.iter(value);\n}\n";

fn counter_project() -> Project {
    Project::new(&[
        ("paco.mod", "module = \"app\"\n"),
        ("counter.paco", "module counter;\n\npub fn value() -> i64 {\n    one()\n}\n"),
        ("one.paco", "module counter;\n\nfn one() -> i64 {\n    1\n}\n"),
        ("draft.paco", "module draft;\n\nfn unused() {}\n"),
        ("counter_test.paco", COUNTER_TEST),
    ])
}

fn test_links(project: &Project, cache: &Cache, bench: bool) -> usize {
    let links = link_count();
    let file = project.path("counter_test.paco");
    let (binary, names) = build_test_binary(&file, project.dir.path(), BackendChoice::Cranelift, bench, cache, "test")
        .unwrap_or_else(|error| panic!("{error}"));
    assert!(binary.is_file());
    assert_eq!(names, if bench { vec!["speed"] } else { vec!["counts", "other"] });
    link_count() - links
}

#[test]
fn an_unchanged_test_file_is_not_compiled_again() {
    let project = counter_project();
    let (_dir, cache) = fresh_cache(Policy::default());
    assert_eq!(test_links(&project, &cache, false), 1);
    assert_eq!(test_links(&project, &cache, false), 0);
    assert_eq!(test_links(&project, &cache, true), 1, "benchmarks are another binary");
    assert_eq!(test_links(&project, &cache, false), 0, "which leaves the one of the tests alone");
}

#[test]
fn a_change_to_what_a_test_file_is_built_from_compiles_it_again() {
    let project = counter_project();
    let (_dir, cache) = fresh_cache(Policy::default());
    assert_eq!(test_links(&project, &cache, false), 1);
    for (name, source) in [
        ("counter_test.paco", format!("{COUNTER_TEST}\nfn helper() {{}}\n")),
        ("one.paco", "module counter;\n\nfn one() -> i64 {\n    2\n}\n".to_string()),
        ("two.paco", "module counter;\n\nfn two() -> i64 {\n    2\n}\n".to_string()),
        ("draft.paco", "module counter;\n\nfn joined() {}\n".to_string()),
        ("paco.mod", "module = \"renamed\"\n".to_string()),
    ] {
        fs::write(project.path(name), source).unwrap();
        assert_eq!(test_links(&project, &cache, false), 1, "after a change to {name}");
        assert_eq!(test_links(&project, &cache, false), 0);
    }
}

#[test]
fn a_cached_test_binary_still_runs_and_reports() {
    let project = counter_project();
    let (_dir, cache) = fresh_cache(Policy::default());
    let paco = |args: &[&str]| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_paco"));
        let output = command.arg("test").arg(project.dir.path()).args(args).env("PACO_CACHE", cache.root()).output();
        let output = output.unwrap();
        String::from_utf8_lossy(&output.stdout).into_owned() + &String::from_utf8_lossy(&output.stderr)
    };
    let first = paco(&[]);
    assert!(first.contains("2 passed; 0 failed"), "{first}");
    assert_eq!(paco(&[]), first);
    let filtered = paco(&["other"]);
    assert!(filtered.contains("::other ... ok") && filtered.contains("1 passed; 0 failed"), "{filtered}");
    assert_eq!(manifests(&cache).len(), 1, "a filter runs the same binary");
    fs::write(project.path("one.paco"), "module counter;\n\nfn one() -> i64 {\n    2\n}\n").unwrap();
    let failed = paco(&[]);
    assert!(failed.contains("::counts ... FAILED") && failed.contains("1 passed; 1 failed"), "{failed}");
    assert_eq!(paco(&[]), failed, "a failure isn't remembered, it happens again");
}

#[test]
fn pointing_a_dependency_elsewhere_in_paco_mod_invalidates_the_entry() {
    let project = Project::new(&[("paco.mod", &library_manifest("one")), ("main.paco", LIBRARY_MAIN)]);
    for (name, version) in [("one", 1), ("two", 2)] {
        fs::create_dir_all(project.path(name).join("src")).unwrap();
        let source = format!("pub fn version() -> i64 {{\n    {version}\n}}\n");
        fs::write(project.path(name).join("src").join("lib.paco"), source).unwrap();
    }
    let (_dir, cache) = fresh_cache(Policy::default());
    let links = link_count();
    build_cached(&project.path("main.paco"), &cache, "test").unwrap();
    let first = build_cached(&project.path("main.paco"), &cache, "test").unwrap();
    assert_eq!(link_count() - links, 1, "an unchanged project is a cache hit");
    assert_eq!(run(&first.binary), "1\n");

    fs::write(project.path("paco.mod"), library_manifest("two")).unwrap();
    let second = build_cached(&project.path("main.paco"), &cache, "test").unwrap();
    assert_eq!(run(&second.binary), "2\n");
}

#[test]
fn a_compiler_range_added_to_paco_mod_is_checked_despite_the_cached_binary() {
    let main = "fn main() {\n    print(1);\n}\n";
    let too_new = "module = \"app\"\npaco = \">=99.0\"\n";
    let edited = Project::new(&[("paco.mod", "module = \"app\"\n"), ("main.paco", main)]);
    let created = Project::new(&[("main.paco", main)]);
    for project in [edited, created] {
        let (_dir, cache) = fresh_cache(Policy::default());
        build_cached(&project.path("main.paco"), &cache, "test").unwrap();
        fs::write(project.path("paco.mod"), too_new).unwrap();
        let error =
            build_cached(&project.path("main.paco"), &cache, "test").err().expect("the range excludes this paco");
        assert!(error.contains(">=99.0"), "{error}");
    }
}

#[test]
fn a_different_compiler_version_does_not_reuse_entries() {
    let project = Project::new(&[("main.paco", MAIN), ("helper.paco", &helper(3))]);
    let (_dir, cache) = fresh_cache(Policy::default());
    let links = link_count();
    build_cached(&project.path("main.paco"), &cache, "paco 1").unwrap();
    build_cached(&project.path("main.paco"), &cache, "paco 2").unwrap();
    build_cached(&project.path("main.paco"), &cache, "paco 2").unwrap();
    assert_eq!(link_count() - links, 2);
}

#[test]
fn a_program_that_fails_checking_leaves_nothing_in_the_cache() {
    let project = Project::new(&[("main.paco", "fn main() {\n    let x: i64 = \"text\";\n}\n")]);
    let (_dir, cache) = fresh_cache(Policy::default());
    let error = build_cached(&project.path("main.paco"), &cache, "test").err().expect("a type error");
    assert!(error.contains("PACO-E0302"), "{error}");
    assert!(manifests(&cache).is_empty());
    assert_eq!(fs::read_dir(cache.root().join("tmp")).unwrap().count(), 0);
}

fn set_age(path: &Path, hours: u64) {
    let file = fs::File::options().append(true).open(path).expect("cache file should open");
    file.set_modified(SystemTime::now() - Duration::from_secs(hours * 60 * 60))
        .expect("cache file's mtime should be settable");
}

#[test]
fn pruning_removes_the_least_recently_used_entries_first() {
    let project = Project::new(&[
        ("one.paco", "fn main() {\n    print(1);\n}\n"),
        ("two.paco", "fn main() {\n    print(2);\n}\n"),
        ("three.paco", "fn main() {\n    print(3);\n}\n"),
    ]);
    // The policy fits `one` and `two` (measured directly, since a binary's
    // size varies with its embedded source file name and, on Windows,
    // COFF's page alignment) but not all three.
    let size = |binary: &std::path::Path| {
        let dwarf = fs::metadata(paco_driver::cache::debug_file(binary)).map_or(0, |metadata| metadata.len());
        fs::metadata(binary).unwrap().len() + dwarf
    };
    let two_entries = {
        let (_dir, cache) = fresh_cache(Policy::default());
        size(&build_cached(&project.path("one.paco"), &cache, "test").unwrap().binary)
            + size(&build_cached(&project.path("two.paco"), &cache, "test").unwrap().binary)
    };
    let policy =
        Policy { max_size: two_entries + two_entries / 10, prune_interval: Duration::ZERO, ..Policy::default() };
    let (_dir, cache) = fresh_cache(policy);
    let one = build_cached(&project.path("one.paco"), &cache, "test").unwrap().binary;
    let two = build_cached(&project.path("two.paco"), &cache, "test").unwrap().binary;
    assert!(one.exists() && two.exists(), "the policy must fit both entries before the third is built");
    for manifest in manifests(&cache) {
        let text = fs::read_to_string(&manifest).unwrap();
        let output = if text.contains(&one.file_stem().unwrap().to_string_lossy().to_string()) { 3 } else { 2 };
        set_age(&manifest, output);
    }
    let three = build_cached(&project.path("three.paco"), &cache, "test").unwrap().binary;
    assert!(!one.exists(), "the oldest entry is removed");
    assert!(two.exists() && three.exists());
    assert_eq!(manifests(&cache).len(), 2);
}

#[test]
fn a_cache_that_grows_fast_is_pruned_before_the_interval_ends() {
    let project = Project::new(&[("main.paco", "fn main() {\n    print(1);\n}\n")]);
    let main = project.path("main.paco");
    let build = |cache: &Cache| build_cached(&main, cache, "test").unwrap().binary;
    let size = {
        let (_dir, cache) = fresh_cache(Policy::default());
        fs::metadata(build(&cache)).unwrap().len()
    };
    // Room for two binaries, so half of one is reason enough to prune.
    let (_dir, cache) = fresh_cache(Policy { max_size: size * 2, ..Policy::default() });
    let mut built = Vec::new();
    for edit in 0..4 {
        fs::write(&main, format!("fn main() {{\n    print({edit});\n}}\n")).unwrap();
        built.iter().filter(|binary: &&PathBuf| binary.exists()).for_each(|binary| set_age(binary, 1));
        built.push(build(&cache));
    }
    let left: Vec<bool> = built.iter().map(|binary| binary.exists()).collect();
    assert_eq!(left, [false, false, false, true], "each edit leaves the binary before it to no manifest");
}

#[test]
fn a_binary_published_a_moment_ago_is_not_pruned() {
    let project = Project::new(&[("main.paco", "fn main() {\n    print(1);\n}\n")]);
    let (_dir, cache) = fresh_cache(Policy { max_size: 1, prune_interval: Duration::ZERO, ..Policy::default() });
    assert!(build_cached(&project.path("main.paco"), &cache, "test").unwrap().binary.exists());
}

#[test]
fn pruning_removes_entries_unused_for_longer_than_the_age_limit() {
    let project = Project::new(&[
        ("old.paco", "fn main() {\n    print(1);\n}\n"),
        ("new.paco", "fn main() {\n    print(2);\n}\n"),
    ]);
    let policy = Policy { max_age: Duration::from_secs(60 * 60), prune_interval: Duration::ZERO, ..Policy::default() };
    let (_dir, cache) = fresh_cache(policy);
    let old = build_cached(&project.path("old.paco"), &cache, "test").unwrap().binary;
    for manifest in manifests(&cache) {
        set_age(&manifest, 2);
    }
    let new = build_cached(&project.path("new.paco"), &cache, "test").unwrap().binary;
    assert!(!old.exists() && new.exists());
}

#[test]
fn clean_empties_the_cache_and_removes_build_outputs() {
    let project = Project::new(&[("main.paco", "fn main() {\n    print(1);\n}\n")]);
    let (dir, cache) = fresh_cache(Policy::default());
    build_cached(&project.path("main.paco"), &cache, "test").unwrap();
    let paco = |args: &[&str]| {
        let output =
            Command::new(env!("CARGO_BIN_EXE_paco")).args(args).env("PACO_CACHE", cache.root()).output().unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    };
    paco(&["clean", "--cache"]);
    assert_eq!(fs::read_dir(cache.root()).unwrap().count(), 0);

    let main = project.path("main.paco");
    let main_binary = project.path(&format!("main{}", std::env::consts::EXE_SUFFIX));
    paco(&["build", main.to_str().unwrap()]);
    assert!(main_binary.exists());
    paco(&["clean", main.to_str().unwrap()]);
    assert!(!main_binary.exists());
    assert!(main.exists());
    drop(dir);
}
