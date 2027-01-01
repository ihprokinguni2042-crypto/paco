//! `paco get` fetches what the `paco.mod` of each dependency lists (#635).

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use crate::scratch;

/// `example.com/team/<name>` for each repository in `repos`, and a project in `app`.
struct World {
    dir: scratch::Scratch,
}

impl World {
    fn new(name: &str) -> World {
        let dir = scratch::dir(name);
        fs::create_dir_all(dir.join("app")).expect("the scratch directory should be writable");
        World { dir }
    }

    /// Commits `name.paco` and a `paco.mod` with `dependencies` on `main`, and tags
    /// it. A tag that is already there moves.
    fn publish(&self, name: &str, tag: &str, source: &str, dependencies: &[&str]) {
        let repo = self.dir.join("repos").join(name);
        let git = |args: &[&str]| {
            let output = Command::new("git").arg("-C").arg(&repo).args(args).output().expect("git should be installed");
            assert!(output.status.success(), "git {args:?}: {}", String::from_utf8_lossy(&output.stderr));
        };
        if !repo.is_dir() {
            fs::create_dir_all(repo.join("src")).expect("the scratch directory should be writable");
            git(&["init", "--quiet", "--initial-branch", "main"]);
        }
        fs::write(repo.join("src").join(format!("{name}.paco")), format!("module {name};\n\n{source}"))
            .expect("the scratch directory should be writable");
        fs::write(repo.join("paco.mod"), manifest(&format!("example.com/team/{name}"), "", dependencies))
            .expect("the scratch directory should be writable");
        git(&["add", "."]);
        git(&["-c", "user.name=Test", "-c", "user.email=test@example.com", "commit", "--quiet", "-m", tag]);
        git(&["tag", "--force", tag]);
    }

    fn app(&self, fields: &str, dependencies: &[&str], main: &str) {
        fs::write(self.dir.join("app/paco.mod"), manifest("app", fields, dependencies))
            .expect("the scratch directory should be writable");
        fs::write(self.dir.join("app/main.paco"), format!("module app;\n\n{main}"))
            .expect("the scratch directory should be writable");
    }

    fn lock(&self) -> PathBuf {
        self.dir.join("app/paco.lock")
    }

    /// Whether `paco <args>` in the project succeeds, and what it prints.
    fn paco(&self, args: &[&str]) -> (bool, String) {
        let output = Command::new(env!("CARGO_BIN_EXE_paco"))
            .args(args)
            .current_dir(self.dir.join("app"))
            .env("PACO_PKG_CACHE", self.dir.join("packages"))
            .env("PACO_CACHE", self.dir.join("binaries"))
            .env("GIT_CONFIG_COUNT", "1")
            .env("GIT_CONFIG_KEY_0", format!("url.{}.insteadOf", file_url(&self.dir.join("repos"))))
            .env("GIT_CONFIG_VALUE_0", "https://example.com/team/")
            .output()
            .expect("paco should run");
        let text = [output.stdout, output.stderr].map(|bytes| String::from_utf8_lossy(&bytes).into_owned()).concat();
        (output.status.success(), text)
    }

    fn succeeds(&self, args: &[&str]) -> String {
        let (success, text) = self.paco(args);
        assert!(success, "paco {args:?} failed: {text}");
        text
    }

    fn fails(&self, args: &[&str]) -> String {
        let (success, text) = self.paco(args);
        assert!(!success, "paco {args:?} succeeded: {text}");
        text
    }
}

fn file_url(dir: &Path) -> String {
    let path = dir.to_str().expect("a scratch path is UTF-8").replace('\\', "/");
    format!("file:///{}/", path.trim_start_matches('/'))
}

/// Each dependency is `name = source`, the source in TOML.
fn manifest(module: &str, fields: &str, dependencies: &[&str]) -> String {
    let lines: String = dependencies
        .iter()
        .map(|dependency| {
            let (name, source) = dependency.split_once(" = ").expect("a dependency is `name = source`");
            format!("\"example.com/team/{name}\" = {source}\n")
        })
        .collect();
    format!("module = \"{module}\"\n{fields}\n[dependencies]\n{lines}")
}

const ONE: &str = "pub fn value() -> i64 { 1 }\n";
const TWO: &str = "pub fn value() -> i64 { 2 }\n";

/// `name` adds ten to the value of `next`.
fn over(next: &str) -> String {
    format!("use example.com/team/{next};\n\npub fn value() -> i64 {{ {next}::value() + 10 }}\n")
}

fn main_with(name: &str) -> String {
    format!("use example.com/team/{name};\n\nfn main() {{\n    print({name}::value())\n}}\n")
}

#[test]
fn a_project_lists_only_what_it_imports() {
    let world = World::new("transitive_chain");
    world.publish("low", "v1.0.0", ONE, &[]);
    world.publish("mid", "v1.0.0", &over("low"), &["low = \"v1.0.0\""]);
    world.publish("top", "v1.0.0", &over("mid"), &["mid = \"v1.0.0\""]);
    world.app("", &["top = \"v1.0.0\""], &main_with("top"));

    let error = world.fails(&["check", "main.paco"]);
    assert!(error.contains("cannot find `example.com/team/top`: `paco.mod` declares it"), "{error}");

    world.succeeds(&["get"]);
    let lock = fs::read_to_string(world.lock()).unwrap();
    assert_eq!(lock.matches("[[package]]").count(), 3, "{lock}");
    world.succeeds(&["check", "main.paco"]);
    assert_eq!(world.succeeds(&["run", "main.paco"]), "21\n");
    assert_eq!(world.succeeds(&["mod", "tidy"]), "");

    world.succeeds(&["get"]);
    assert_eq!(fs::read_to_string(world.lock()).unwrap(), lock);

    // Being in paco.lock is not enough for the project's own files.
    world.app("", &["top = \"v1.0.0\""], &main_with("low"));
    let error = world.fails(&["check", "main.paco"]);
    assert!(error.contains("cannot find `example.com/team/low`, which this program imports"), "{error}");

    // One that a dependency brings anyway does nothing in paco.mod.
    world.app("", &["top = \"v1.0.0\"", "low = \"v1.0.0\""], &main_with("top"));
    let tidy = world.succeeds(&["mod", "tidy"]);
    assert!(tidy.starts_with("redundant dependency in paco.mod: example.com/team/low"), "{tidy}");
    world.app("", &["top = \"v1.0.0\"", "low = { path = \"../repos/low\" }"], &main_with("top"));
    assert_eq!(world.succeeds(&["mod", "tidy"]), "");
}

#[test]
fn a_dependency_raises_the_version_in_the_project() {
    let world = World::new("transitive_raise");
    world.publish("low", "v1.0.0", ONE, &[]);
    world.publish("low", "v1.1.0", TWO, &[]);
    world.publish("mid", "v1.0.0", &over("low"), &["low = \"v1.1.0\""]);
    let main = "use example.com/team/low;\nuse example.com/team/mid;\n\nfn main() {\n    print(low::value() + mid::value())\n}\n";
    world.app("", &["low = \"v1.0.0\"", "mid = \"v1.0.0\""], main);

    let output = world.succeeds(&["get"]);
    let raised =
        "`example.com/team/low` is at v1.1.0 and not the v1.0.0 in paco.mod, because `example.com/team/mid` needs it";
    assert!(output.contains(raised), "{output}");
    assert_eq!(world.succeeds(&["run", "main.paco"]), "14\n");
    let lock = fs::read_to_string(world.lock()).unwrap();
    assert!(world.succeeds(&["get"]).contains(raised));
    assert_eq!(fs::read_to_string(world.lock()).unwrap(), lock);

    // Another version in paco.mod needs another `paco get`.
    world.app("", &["low = \"v1.2.0\"", "mid = \"v1.0.0\""], main);
    let error = world.fails(&["check", "main.paco"]);
    assert!(error.contains("run `paco get`"), "{error}");
}

#[test]
fn an_error_of_paco_get_writes_nothing() {
    let world = World::new("transitive_conflict");
    world.publish("low", "v1.0.0", ONE, &[]);
    world.publish("low", "v2.0.0", TWO, &[]);
    world.publish("mid", "v1.0.0", &over("low"), &["low = \"v1.0.0\""]);
    world.publish("top", "v1.0.0", &over("low"), &["low = \"v2.0.0\""]);
    world.publish("wip", "v1.0.0", &over("low"), &["low = { branch = \"main\" }"]);

    world.app("", &["mid = \"v1.0.0\"", "top = \"v1.0.0\""], &main_with("mid"));
    let error = world.fails(&["get"]);
    assert!(error.contains("two versions of `example.com/team/low` are needed"), "{error}");
    assert!(error.contains("v1.0.0 by paco.mod -> example.com/team/mid\n"), "{error}");
    assert!(error.contains("v2.0.0 by paco.mod -> example.com/team/top\n"), "{error}");
    assert!(!world.lock().exists());

    world.app("", &["wip = \"v1.0.0\""], &main_with("wip"));
    let error = world.fails(&["get"]);
    assert!(error.contains("`example.com/team/wip` asks for `example.com/team/low` by `branch`"), "{error}");
    assert!(!world.lock().exists());

    world.app("", &["wip = \"v1.0.0\"", "low = \"v2.0.0\""], &main_with("wip"));
    world.succeeds(&["get"]);
    assert_eq!(world.succeeds(&["run", "main.paco"]), "12\n");
}

/// Two projects share the package cache, and the tag or branch moves between
/// them (#719). The lock file is all that tells one from the other.
#[test]
fn projects_with_other_commits_of_a_version_share_the_cache() {
    for (name, source) in [("tag", "\"v1.0.0\""), ("branch", "{ branch = \"main\" }")] {
        let world = World::new(&format!("shared_cache_{name}"));
        let get = || {
            world.succeeds(&["get"]);
            fs::read_to_string(world.lock()).unwrap()
        };
        world.app("", &[&format!("low = {source}")], &main_with("low"));
        world.publish("low", "v1.0.0", ONE, &[]);
        let first = get();
        world.publish("low", "v1.0.0", TWO, &[]);

        // A project without a lock file gets what the repository has now.
        fs::remove_file(world.lock()).unwrap();
        let second = get();
        assert_ne!(first, second, "{name}");
        assert_eq!(world.succeeds(&["run", "main.paco"]), "2\n", "{name}");

        // One with a lock file from another machine gets its commit, and then
        // needs the repository no more.
        fs::remove_dir_all(world.dir.join("packages")).unwrap();
        for (lock, printed) in [(&first, "1\n"), (&second, "2\n")] {
            fs::write(world.lock(), lock).unwrap();
            assert!(world.fails(&["run", "main.paco"]).contains("run `paco get`"), "{name}");
            assert_eq!(get(), *lock, "{name}");
            assert_eq!(world.succeeds(&["run", "main.paco"]), printed, "{name}");
        }
        fs::rename(world.dir.join("repos"), world.dir.join("gone")).unwrap();
        for (lock, printed) in [(&first, "1\n"), (&second, "2\n")] {
            fs::write(world.lock(), lock).unwrap();
            assert_eq!(get(), *lock, "{name}");
            assert_eq!(world.succeeds(&["run", "main.paco"]), printed, "{name}");
        }
        fs::remove_file(world.lock()).unwrap();
        assert!(world.fails(&["get"]).contains("could not fetch dependency `example.com/team/low`"), "{name}");
    }
}

#[test]
fn a_dependency_cannot_write_outside_the_package_cache() {
    let world = World::new("transitive_escape");
    world.publish("low", "v1.0.0", ONE, &[]);
    for (name, request) in [("up", "../../../../low = \"v1.0.0\""), ("tag", "low = \"x/../../../../../low\"")] {
        world.publish(name, "v1.0.0", ONE, &[request]);
        world.app("", &[&format!("{name} = \"v1.0.0\"")], &main_with(name));
        let error = world.fails(&["get"]);
        assert!(error.contains("is not a module path and a version"), "{error}");
    }
}

#[test]
fn native_code_deep_in_the_tree_still_needs_the_projects_trust() {
    let world = World::new("transitive_ffi");
    let native = "extern \"C\" {\n    fn getpid() -> i32;\n}\n\npub fn value() -> i64 {\n    let pid = unsafe { getpid() };\n    (pid as i64) * 0 + 1\n}\n";
    world.publish("low", "v1.0.0", native, &[]);
    world.publish("mid", "v1.0.0", &over("low"), &["low = \"v1.0.0\""]);
    world.app("", &["mid = \"v1.0.0\""], &main_with("mid"));
    world.succeeds(&["get"]);
    let error = world.fails(&["check", "main.paco"]);
    assert!(error.contains("PACO-E1010") && error.contains("`example.com/team/low` uses"), "{error}");

    world.app("ffi = [\"example.com/team/low\"]\n", &["mid = \"v1.0.0\""], &main_with("mid"));
    world.succeeds(&["get"]);
    world.succeeds(&["check", "main.paco"]);
}

#[test]
fn the_paco_range_of_every_module_is_checked() {
    let world = World::new("transitive_range");
    world.publish("low", "v1.0.0", ONE, &[]);
    world.publish("mid", "v1.0.0", &over("low"), &["low = \"v1.0.0\""]);
    world.app("", &["mid = \"v1.0.0\""], &main_with("mid"));
    world.succeeds(&["get"]);
    // What the cache says from here on doesn't hide a change in a dependency's `paco.mod`.
    world.succeeds(&["check", "main.paco"]);
    let commit = paco_driver::git::resolve_ref(&world.dir.join("repos/low"), "HEAD").unwrap();
    let cached = world.dir.join(format!("packages/example.com/team/low@{commit}/paco.mod"));
    let text = fs::read_to_string(&cached).unwrap();
    fs::write(&cached, format!("paco = \">=999.0\"\n{text}")).unwrap();
    let error = world.fails(&["check", "main.paco"]);
    assert!(error.contains("`example.com/team/low` requires paco `>=999.0`"), "{error}");
}
