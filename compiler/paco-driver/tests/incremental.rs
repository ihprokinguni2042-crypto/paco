//! What a build takes from the cache is what a clean build makes (#645):
//! random edits to a program, each built with the cache of the edits before
//! it and with an empty one, and compared byte by byte.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use object::{Object, ObjectSymbol};

/// Adds a line to a `String`.
macro_rules! line {
    ($text:ident, $($line:tt)*) => {{
        $text.push_str(&format!($($line)*));
        $text.push('\n');
    }};
}

/// How many programs are edited at the same time.
const PROGRAMS: u64 = 4;

/// How many edits each program gets: `PACO_RANDOM_EDITS` has the total.
fn edits() -> usize {
    let total: usize =
        std::env::var("PACO_RANDOM_EDITS").map_or(20, |edits| edits.parse().expect("PACO_RANDOM_EDITS is a number"));
    total.div_ceil(PROGRAMS as usize)
}

struct Random(u64);

impl Random {
    fn below(&mut self, limit: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 16) as usize % limit
    }
}

/// A `struct`, with a `drop` or not.
#[derive(Clone)]
struct Data {
    name: String,
    fields: usize,
    drops: bool,
}

/// A function from an integer to an `i64`.
#[derive(Clone)]
struct Function {
    name: String,
    /// It only calls functions of a lower rank, so every program ends.
    rank: usize,
    kind: usize,
    constant: usize,
    calls: Option<usize>,
    data: usize,
    parameter: &'static str,
    comment: usize,
    /// Whether `main` calls it.
    is_called: bool,
    wrong: bool,
}

const KINDS: usize = 15;
const EDITS: usize = 17;

#[derive(Clone)]
struct Program {
    data: Vec<Data>,
    functions: Vec<Function>,
    next: usize,
    heading: usize,
    /// Whether `relay` gives its argument to a task, which an `Rc` may not.
    crosses: bool,
    /// What `LIMIT` is.
    limit: usize,
    /// A constant in the module `shared`.
    shared: usize,
}

impl Program {
    fn new(random: &mut Random) -> Self {
        let mut program =
            Self { data: Vec::new(), functions: Vec::new(), next: 0, heading: 0, crosses: false, limit: 40, shared: 5 };
        for index in 0..12 {
            program.data.push(Data { name: format!("Data{index}"), fields: 1 + index % 3, drops: index % 2 == 0 });
        }
        (0..70).for_each(|_| program.add(random));
        program
    }

    fn add(&mut self, random: &mut Random) {
        let rank = self.next;
        self.next += 1;
        let callees: Vec<usize> = self.functions.iter().map(|function| function.rank).collect();
        let function = Function {
            name: format!("step_{rank}"),
            rank,
            kind: rank % KINDS,
            constant: 1 + random.below(90),
            calls: (!callees.is_empty() && random.below(3) == 0).then(|| callees[random.below(callees.len())]),
            data: random.below(self.data.len()),
            parameter: "i64",
            comment: 0,
            is_called: true,
            wrong: false,
        };
        let place = random.below(self.functions.len() + 1);
        self.functions.insert(place, function);
    }

    /// Makes one edit and says what it was.
    fn edit(&mut self, kind: usize, random: &mut Random) -> String {
        let at = random.below(self.functions.len());
        let function = &mut self.functions[at];
        let name = function.name.clone();
        match kind {
            0 => {
                function.constant += 1;
                format!("changes a constant of {name}")
            }
            1 => {
                function.kind = (function.kind + 1) % KINDS;
                format!("gives {name} another body")
            }
            2 => {
                self.add(random);
                "adds a function".to_string()
            }
            3 => {
                let rank = function.rank;
                self.functions.remove(at);
                for function in &mut self.functions {
                    function.calls = function.calls.filter(|called| *called != rank);
                }
                format!("deletes {name}")
            }
            4 => {
                function.name = format!("renamed_{}", self.next);
                self.next += 1;
                format!("renames {name}")
            }
            5 => {
                let function = self.functions.remove(at);
                let place = random.below(self.functions.len() + 1);
                self.functions.insert(place, function);
                format!("moves {name}")
            }
            6 => {
                function.parameter = if function.parameter == "i64" { "i32" } else { "i64" };
                format!("changes the signature of {name}")
            }
            7 => {
                function.comment += 1;
                format!("adds a comment inside {name}")
            }
            8 => {
                self.heading += 1;
                "adds a line at the top".to_string()
            }
            9 => {
                let data = random.below(self.data.len());
                self.data[data].fields = 1 + self.data[data].fields % 4;
                format!("changes the fields of {}", self.data[data].name)
            }
            10 => {
                let data = random.below(self.data.len());
                self.data[data].drops = !self.data[data].drops;
                format!("adds or removes the drop of {}", self.data[data].name)
            }
            11 => {
                let generators: Vec<usize> =
                    (0..self.functions.len()).filter(|at| self.functions[*at].kind == 4).collect();
                let Some(at) = generators.get(random.below(generators.len().max(1))) else {
                    return "finds no generator".to_string();
                };
                self.functions[*at].constant += 1;
                format!("changes what the generator of {} keeps", self.functions[*at].name)
            }
            12 => {
                self.crosses = !self.crosses;
                "changes what the body of relay does".to_string()
            }
            13 => {
                self.limit += 1;
                "changes a constant that other code has".to_string()
            }
            14 => {
                self.shared += 1;
                "changes a body of the other module".to_string()
            }
            15 => {
                function.is_called = !function.is_called;
                format!("makes main call {name} or not")
            }
            _ => {
                function.wrong = !function.wrong;
                format!("makes {name} wrong or right")
            }
        }
    }

    fn source(&self) -> String {
        let mut text = String::new();
        (0..self.heading).for_each(|line| line!(text, "// line {line}"));
        text.push_str(HEAD);
        line!(text, "const LIMIT: i64 = {} * 2;\n", self.limit);
        let relayed = if self.crosses { "let _ = spawn drop_it(v);" } else { "drop_it(v);" };
        line!(text, "fn relay<T>(v: T) {{\n    {relayed}\n}}\n");
        for data in &self.data {
            line!(text, "struct {} {{", data.name);
            (0..data.fields).for_each(|field| line!(text, "    n{field}: i64,"));
            text.push_str("    label: string,\n");
            if data.drops {
                line!(text, "\n    fn drop(&mut self) {{\n        print(self.label.clone());\n    }}");
            }
            text.push_str("}\n\n");
            // Its code depends on the fields of the type and doesn't name any.
            line!(text, "fn carry_{0}(value: {0}) -> {0} {{\n    value\n}}\n", data.name);
        }
        self.functions.iter().for_each(|function| self.function(function, &mut text));
        text.push_str("fn main() {\n    let mut total = 0;\n");
        for function in self.functions.iter().filter(|function| function.is_called) {
            line!(text, "    total = (total + {}(3)) % 100000;", function.name);
        }
        text.push_str("    print(total);\n}\n");
        text
    }

    /// The module `shared`. The program and it name the same instances of
    /// `Vec` with other names for `Item`.
    fn shared(&self) -> String {
        format!(
            "module shared;\n\npub struct Item {{\n    pub label: string,\n}}\n\n\
             pub fn pack(n: i64) -> Vec<Item> {{\n    let mut items = Vec::new();\n    \
             items.push(Item {{ label: n.display() }});\n    \
             items.push(Item {{ label: \"{0}\" }});\n    items\n}}\n\n\
             pub fn weigh(items: &Vec<Item>) -> i64 {{\n    items.len() + {0}\n}}\n",
            self.shared
        )
    }

    fn function(&self, function: &Function, text: &mut String) {
        let Function { name, constant, parameter, .. } = function;
        let data = &self.data[function.data];
        let from_x = if *parameter == "i64" { "x" } else { "x as i64" };
        if function.kind == 4 {
            // How many locals live across the `yield` depends on the constant.
            let kept: String = (0..constant % 4).map(|n| format!("    let kept{n} = from * {n};\n")).collect();
            let used: String = (0..constant % 4).map(|n| format!(" + kept{n}")).collect();
            let head = format!("iter fn countdown_{name}(from: i64) -> i64 {{\n{kept}    let mut left = from;");
            let step = format!("        yield left;\n        left = left - 1;\n        print(left{used});");
            line!(text, "{head}\n    while left > 0 {{\n{step}\n    }}\n}}\n");
        }
        line!(text, "fn {name}(x: {parameter}) -> i64 {{\n    let n = {from_x};");
        (0..function.comment).for_each(|line| line!(text, "    // comment {line}"));
        if function.wrong {
            line!(text, "    let wrong: string = n;");
        }
        let called = function.calls.and_then(|rank| self.functions.iter().find(|called| called.rank == rank));
        let called = called.map_or("n".to_string(), |called| format!("{}(3)", called.name));
        line!(text, "    let base = {called};");
        let fields: String = (0..data.fields).map(|field| format!(", n{field}: n + {field}")).collect();
        let body = match function.kind {
            0 => format!("base * {constant} + n / (n + 1)"),
            1 => format!(
                "let mut items: Vec<string> = Vec::new();\n    items.push(\"{name}\");\n    items.push(n.display());\n    \
                 base + items.len() + {constant}"
            ),
            2 => format!(
                "let label = \"captured {constant}\";\n    let mut add = |m: i64| m + base + label.len();\n    \
                 apply(&mut add, n)"
            ),
            3 => {
                format!(
                    "let value = carry_{0}({0} {{ label: \"{name}\"{fields} }});\n    base + value.n0 * {constant}",
                    data.name
                )
            }
            4 => format!(
                "let mut sum = base;\n    for item in countdown_{name}(n + 4) {{\n        sum = sum + item;\n    }}\n    sum"
            ),
            5 => format!(
                "let shape = if n > {constant} {{ Shape::Named(\"big\") }} else {{ Shape::Sized(n, base) }};\n    \
                 match shape {{\n        Shape::Named(text) => text.len(),\n        \
                 Shape::Sized(a, b) => a + b,\n    }}"
            ),
            6 => format!("let task = spawn {{ base + {constant} }};\n    task.join().unwrap_or(0)"),
            7 => format!(
                "let held = keep({} {{ label: \"{name}\"{fields} }}, {constant});\n    held.second + held.first.n0 + base",
                data.name
            ),
            8 => format!("middle(Rc::new({constant}));\n    base + {constant}"),
            // A warning.
            9 => format!("risky(n);\n    base + {constant}"),
            10 => format!("base * LIMIT + {constant}"),
            11 => format!(
                "let mut items = shared::pack({constant});\n    \
                 items.push(shared::Item {{ label: n.display() }});\n    base + shared::weigh(&items)"
            ),
            12 => format!(
                "let mark = Mark {{ n: n, label: \"{name}\" }};\n    \
                 if mark == mark.clone() {{ base + {constant} }} else {{ base }}"
            ),
            // The one that calls `clamp` of the prelude.
            13 => format!("base + n.clamp(0, {constant})"),
            _ => format!(
                "let speaker: Box<dyn Speak> = Box::new(Loud {{ by: {constant} }});\n    base + speaker.speak(n)"
            ),
        };
        line!(text, "    {body}\n}}\n");
    }
}

const HEAD: &str = r#"use stdlib::string;
use shared;

#[derive(Clone, Eq)]
struct Mark {
    n: i64,
    label: string,
}

enum Shape {
    Named(string),
    Sized(i64, i64),
}

trait Speak {
    fn speak(&self, n: i64) -> i64;
}

struct Loud {
    by: i64,
}

methods Loud: Speak {
    fn speak(&self, n: i64) -> i64 {
        n * self.by
    }
}

struct Held<T> {
    first: T,
    second: i64,
}

fn keep<T>(first: T, second: i64) -> Held<T> {
    Held { first: first, second: second }
}

fn drop_it<T>(v: T) {
    let _ = v;
}

fn middle<U>(v: U) {
    relay(Some(v));
}

fn risky(n: i64) -> Result<i64, string> {
    Ok(n)
}

fn apply(f: &mut fn(i64) -> i64, n: i64) -> i64 {
    f(n)
}

"#;

/// What a build gives: the binary, when it works, and everything printed.
fn build(source: &Path, cache: &Path, verify: bool) -> (Option<Vec<u8>>, String) {
    let binary = source.with_extension(std::env::consts::EXE_EXTENSION);
    let _ = fs::remove_file(&binary);
    let output = Command::new(env!("CARGO_BIN_EXE_paco"))
        .args(["build", source.to_str().expect("the path is text")])
        .env("PACO_CACHE", cache)
        .env("PACO_CACHE_VERIFY", if verify { "1" } else { "0" })
        .output()
        .expect("paco should start");
    let printed = [output.stdout, output.stderr].concat();
    (fs::read(binary).ok(), String::from_utf8_lossy(&printed).into_owned())
}

/// What `paco check --json` prints.
fn check(source: &Path, cache: &Path) -> String {
    let mut command = Command::new(env!("CARGO_BIN_EXE_paco"));
    let output = command.args(["check", "--json"]).arg(source).env("PACO_CACHE", cache).output();
    String::from_utf8_lossy(&output.expect("paco should start").stdout).into_owned()
}

#[test]
fn random_edits_build_what_a_clean_build_does() {
    std::thread::scope(|scope| {
        for seed in 1..=PROGRAMS {
            scope.spawn(move || edit_one_program(seed as usize, Random(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15))));
        }
    });
}

fn edit_one_program(seed: usize, mut random: Random) {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let source = dir.path().join("main.paco");
    let (kept, aside) = (dir.path().join("cache"), dir.path().join("aside"));
    let mut program = Program::new(&mut random);
    let mut edit = "is the first".to_string();
    for number in 0..=edits() {
        let text = program.source();
        fs::write(&source, &text).expect("the program is written");
        fs::write(dir.path().join("shared.paco"), program.shared()).expect("the module is written");
        let incremental = build(&source, &kept, false);
        // At the same path, because a macOS binary has the paths of its objects.
        fs::rename(&kept, &aside).expect("the cache is moved");
        let clean = build(&source, &kept, false);
        let clean_check = check(&source, &kept);
        // A program with an error makes no cache.
        let _ = fs::remove_dir_all(&kept);
        fs::rename(&aside, &kept).expect("the cache is moved back");
        assert_eq!(incremental.1, clean.1, "edit {number}, which {edit}, prints something else:\n{text}");
        assert!(incremental.0 == clean.0, "edit {number}, which {edit}, makes another binary:\n{text}");
        for checked in [check(&source, &kept), check(&source, &kept)] {
            assert_eq!(checked, clean_check, "edit {number}, which {edit}, in `paco check`");
        }
        let wrong = program.functions.iter().any(|function| function.wrong || program.crosses && function.kind == 8);
        assert_eq!(clean.0.is_some(), !wrong, "edit {number}: {}\n{text}", clean.1);
        // A program stays wrong for one edit.
        program.functions.iter_mut().for_each(|function| function.wrong = false);
        program.crosses = false;
        // The short run has every kind of edit too.
        let kind = if number < EDITS { (seed * edits() + number) % EDITS } else { random.below(EDITS) };
        edit = program.edit(kind, &mut random);
    }
    program.functions.iter_mut().for_each(|function| function.wrong = false);
    program.crosses = false;
    fs::write(&source, program.source()).expect("the program is written");
    fs::write(dir.path().join("shared.paco"), program.shared()).expect("the module is written");
    let (binary, printed) = build(&source, &kept, true);
    assert!(binary.is_some(), "a build that verifies the cache fails: {printed}");
    let run =
        Command::new(source.with_extension(std::env::consts::EXE_EXTENSION)).output().expect("the program starts");
    assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
}

/// The names in the cache of the groups that have code.
fn groups(cache: &Path) -> Vec<PathBuf> {
    let entries =
        fs::read_dir(cache.join("objects")).expect("the cache has objects").flatten().map(|entry| entry.path());
    let mut groups: Vec<_> =
        entries.filter(|path| path.extension().is_some_and(|extension| extension == "o")).collect();
    groups.sort();
    groups
}

/// `taskset` gives the compiler one core, so it starts no threads.
#[test]
#[cfg(target_os = "linux")]
fn the_number_of_threads_does_not_change_the_program() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("main.paco");
    let program = Program::new(&mut Random(7));
    fs::write(&source, program.source()).unwrap();
    fs::write(dir.path().join("shared.paco"), program.shared()).unwrap();
    let built = |cache: &str, prefix: &[&str]| {
        let command = [prefix, &[env!("CARGO_BIN_EXE_paco"), "build"]].concat();
        let cache = dir.path().join(cache);
        let run = Command::new(command[0]).args(&command[1..]).arg(&source).env("PACO_CACHE", &cache).output().unwrap();
        assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
        let names: Vec<_> = groups(&cache).iter().map(|path| path.file_name().unwrap().to_owned()).collect();
        assert!(names.len() > 1);
        (names, fs::read(source.with_extension("")).unwrap())
    };
    let several = built("several", &[]);
    assert!(built("one", &["taskset", "-c", "0"]) == several, "one thread gives another program");
}

#[test]
fn an_edit_generates_only_the_group_it_is_in() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("main.paco");
    let cache = dir.path().join("cache");
    let mut program = Program::new(&mut Random(7));
    let generated = |program: &Program| {
        let before = if cache.exists() { groups(&cache).len() } else { 0 };
        fs::write(&source, program.source()).unwrap();
        fs::write(dir.path().join("shared.paco"), program.shared()).unwrap();
        let (binary, printed) = build(&source, &cache, false);
        assert!(binary.is_some(), "{printed}");
        groups(&cache).len() - before
    };
    assert!(generated(&program) > 1);

    program.functions[20].constant += 1;
    assert_eq!(generated(&program), 1, "a change in one body");
    program.functions[20].comment += 1;
    assert_eq!(generated(&program), 0, "a comment in a body");
    let function = program.functions.remove(3);
    program.functions.push(function);
    program.heading += 1;
    // `main` calls the functions in the order they are in.
    assert_eq!(generated(&program), 1, "a function that moved, and a line above all of them");

    // A damaged object is generated again.
    let damaged = groups(&cache);
    damaged.iter().for_each(|path| fs::write(path, b"damaged").unwrap());
    let (binary, printed) = build(&source, &cache, false);
    assert!(binary.is_some(), "{printed}");
    assert!(damaged.iter().any(|path| fs::read(path).unwrap() != b"damaged"));
}

/// Whether an object in the cache has the code of each of `functions`.
fn has_code<const N: usize>(cache: &Path, functions: [&str; N]) -> [bool; N] {
    let objects: Vec<_> = groups(cache).iter().map(|path| fs::read(path).expect("the object is there")).collect();
    let files = objects.iter().map(|bytes| object::File::parse(&**bytes).expect("the object parses"));
    let defined = |file: object::File| -> Vec<String> {
        let symbols = file.symbols().filter(|symbol| symbol.is_definition());
        symbols.filter_map(|symbol| Some(symbol.name().ok()?.to_string())).collect()
    };
    let names: Vec<String> = files.flat_map(defined).collect();
    functions.map(|function| names.iter().any(|name| name.ends_with(function)))
}

const REACHES: &str = r#"struct Loud {
    n: i64,

    fn drop(&mut self) {
        print(self.n.signum());
    }
}

fn clamped(n: i64) -> i64 {
    n.clamp(0, 5)
}

fn powered(n: i64) -> i64 {
    let loud = Loud { n: n };
    apply(rooted, loud.n.pow(2))
}

fn rooted(n: i64) -> i64 {
    n.rem_euclid(7)
}

fn apply(f: fn(i64) -> i64, n: i64) -> i64 {
    f(n)
}

fn main() {
    print(BODY);
}
"#;

/// The linker leaves out what nothing refers to, so this looks at the objects.
#[test]
fn only_what_a_program_reaches_has_code() {
    let of_clamped = ["root::clamped", "i64::clamp"];
    // Called, called by a `drop`, and called by a function that is a value.
    let of_powered = ["root::powered", "i64::pow", "Loud::drop", "i64::signum", "root::rooted", "i64::rem_euclid"];
    for (body, clamped, powered) in [("1", false, false), ("clamped(9)", true, false), ("powered(3)", false, true)] {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let (source, cache) = (dir.path().join("main.paco"), dir.path().join("cache"));
        fs::write(&source, REACHES.replace("BODY", body)).expect("the program is written");
        let (binary, printed) = build(&source, &cache, false);
        assert!(binary.is_some(), "{printed}");
        assert_eq!(has_code(&cache, of_clamped), [clamped; 2], "{body}");
        assert_eq!(has_code(&cache, of_powered), [powered; 6], "{body}");
    }
}

/// `paco test` keeps nothing for the next build, which finds what is reached
/// in another way.
#[test]
fn only_what_a_test_reaches_has_code() {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let (source, cache) = (dir.path().join("main_test.paco"), dir.path().join("cache"));
    let program = REACHES.replace("fn main() {\n    print(BODY);", "#[test]\nfn works() {\n    print(powered(3));");
    fs::write(&source, program).expect("the program is written");
    let mut command = Command::new(env!("CARGO_BIN_EXE_paco"));
    let output = command.arg("test").arg(&source).env("PACO_CACHE", &cache).output().expect("paco should start");
    assert!(output.status.success(), "{output:?}");
    let functions = ["root::powered", "i64::pow", "Loud::drop", "i64::signum", "i64::rem_euclid"];
    assert_eq!(has_code(&cache, functions), [true; 5]);
    assert_eq!(has_code(&cache, ["root::clamped", "i64::clamp"]), [false; 2]);
}

/// An edit calls functions that the last build left out, and stops doing it.
#[test]
fn an_edit_builds_what_it_starts_to_call() {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let source = dir.path().join("main.paco");
    let (kept, aside) = (dir.path().join("cache"), dir.path().join("aside"));
    for (body, says) in [
        ("1", "1\n"),
        ("clamped(9)", "5\n"),
        ("powered(3) + clamped(9)", "1\n7\n"),
        ("(0 - 9).abs()", "9\n"),
        ("powered(3)", "1\n2\n"),
        ("2", "2\n"),
    ] {
        fs::write(&source, REACHES.replace("BODY", body)).expect("the program is written");
        let incremental = build(&source, &kept, false);
        let output = Command::new(source.with_extension(std::env::consts::EXE_EXTENSION)).output();
        assert_eq!(String::from_utf8_lossy(&output.expect("the program starts").stdout), says, "{body}");
        fs::rename(&kept, &aside).expect("the cache is moved");
        let clean = build(&source, &kept, false);
        fs::remove_dir_all(&kept).expect("the clean cache is removed");
        fs::rename(&aside, &kept).expect("the cache is moved back");
        assert!(incremental == clean, "{body}: {}{}", incremental.1, clean.1);
    }
}

/// A function that nothing calls has no code, and its errors are still said.
#[test]
fn a_function_that_nothing_calls_still_has_its_errors() {
    let source = |length: i64, body: &str| {
        format!(
            "fn shorter<const N: i64>() -> i64 {{\n    let a = [0; N - 5];\n    a.len()\n}}\n\n\
             fn unused() -> i64 {{\n    shorter<{length}>()\n}}\n\nfn main() {{\n    {body}\n}}\n"
        )
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let (file, cache) = (dir.path().join("main.paco"), dir.path().join("cache"));
    // The edit before the error is another function's.
    for (length, body, is_right) in
        [(6, "print(1);", true), (6, "print(2);", true), (3, "print(2);", false), (7, "print(2);", true)]
    {
        fs::write(&file, source(length, body)).expect("the program is written");
        let (binary, printed) = build(&file, &cache, false);
        assert_eq!(binary.is_some(), is_right, "{length}: {printed}");
        assert_eq!(printed.contains("PACO-E0338"), !is_right, "{length}: {printed}");
    }
    let comptime = "fn unused() -> i64 {\n    comptime { 1 / 0 }\n}\n\nfn main() {}\n";
    fs::write(&file, comptime).expect("the program is written");
    let (binary, printed) = build(&file, &cache, false);
    assert!(binary.is_none() && printed.contains("PACO-E0350"), "{printed}");
}
