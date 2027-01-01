//! `paco query` and `paco rename` on `tests/query/geo`, a project of two
//! modules.

use std::process::Command;

use serde_json::{Value, json};

use crate::lsp::{Client, Geo};

/// Runs `paco` in the project: every line it prints, and whether it succeeded.
fn lines(geo: &Geo, args: &[&str]) -> (Vec<Value>, bool) {
    let output = Command::new(env!("CARGO_BIN_EXE_paco")).args(args).current_dir(geo.root.path()).output();
    let output = output.expect("paco should run");
    let text = String::from_utf8(output.stdout).expect("the output is text");
    let lines = text.lines().map(|line| serde_json::from_str(line).expect("each line is JSON")).collect();
    (lines, output.status.success())
}

/// The payload of a command that succeeds.
fn answer(geo: &Geo, args: &[&str]) -> Value {
    let (lines, succeeded) = lines(geo, args);
    assert!(succeeded, "{args:?}: {lines:?}");
    let [header, answer, result] = lines.as_slice() else { panic!("{args:?}: {lines:?}") };
    assert_eq!(header["type"], "paco");
    assert_eq!((&result["type"], &result["ok"]), (&json!("result"), &json!(true)));
    answer.clone()
}

/// The message of a command that fails.
fn failure(geo: &Geo, args: &[&str]) -> String {
    let (lines, succeeded) = lines(geo, args);
    assert!(!succeeded, "{args:?}: {lines:?}");
    let [_, error, result] = lines.as_slice() else { panic!("{args:?}: {lines:?}") };
    assert_eq!((&error["type"], &result["ok"]), (&json!("error"), &json!(false)));
    error["message"].as_str().expect("a message").to_string()
}

/// `file:line:column` of a location.
fn at(location: &Value) -> String {
    let file = location["file"].as_str().expect("a file").replace('\\', "/");
    format!("{file}:{}:{}", location["line"], location["column"])
}

#[test]
fn a_query_answers_with_one_object() {
    let geo = Geo::new();
    let found = answer(&geo, &["query", "type", "main.paco:6:9"]);
    assert_eq!((&found["type"], &found["query"], &found["ty"]), (&json!("query"), &json!("type"), &json!("i64")));
    assert_eq!(answer(&geo, &["query", "type", "main.paco:6:20"])["expr"]["end"], 70);

    let found = answer(&geo, &["query", "def", "main.paco:6:20"]);
    assert_eq!((&found["kind"], &found["path"]), (&json!("fn"), &json!("geo/shape::area")));
    assert_eq!(at(&found["location"]), "shape/shape.paco:4:8");

    let found = answer(&geo, &["query", "refs", "geo/shape::area"]);
    let refs = found["refs"].as_array().expect("a list");
    assert_eq!(refs.len(), 1);
    assert_eq!(at(&refs[0]["location"]), "main.paco:6:20");
    assert_eq!((&refs[0]["kind"], &refs[0]["in_test"]), (&json!("call"), &json!(false)));

    let found = answer(&geo, &["query", "sig", "geo/shape::area"]);
    let param = |name: &str| json!({"name": name, "ty": "i64", "mode": "copy"});
    assert_eq!(found["params"], json!([param("w"), param("h")]));
    assert_eq!((&found["returns"], &found["doc"]), (&json!("i64"), &json!("Area of a rectangle.")));

    let found = answer(&geo, &["query", "outline", "shape/shape.paco"]);
    assert_eq!((&found["module"], found["items"].as_array().map(Vec::len)), (&json!("geo/shape"), Some(1)));
    assert_eq!((&found["items"][0]["kind"], &found["items"][0]["pub"]), (&json!("fn"), &json!(true)));
}

#[test]
fn the_standard_library_answers_from_any_project() {
    let geo = Geo::new();
    let trim = answer(&geo, &["query", "sig", "stdlib::string::trim"]);
    assert_eq!(trim["params"], json!([{"name": "self", "ty": "&Self", "mode": "borrow"}]));
    // What needs no `use` needs no module either.
    let push = answer(&geo, &["query", "sig", "Vec::push"]);
    assert_eq!(push["path"], "stdlib::core::Vec::push");
    assert_eq!(push["params"][0]["mode"], "borrow_mut");
    let failed = failure(&geo, &["query", "sig", "stdlib::nothing::here"]);
    assert_eq!(failed, "the standard library has no module `nothing`");
}

#[test]
fn a_signature_says_what_a_call_does_to_each_argument() {
    let geo = Geo::new();
    geo.write(
        "main.paco",
        "module geo;\n\n#[derive(Copy, Clone)]\nstruct Dot { x: i64 }\n\nstruct Line { points: Vec<Dot> }\n\nfn mix<T: Copy, U>(a: Dot, b: Line, c: &Line, d: &mut Line, e: T, f: U, g: (i64, Dot), h: [string; 2]) {}\n\nfn main() {}\n",
    );
    let found = answer(&geo, &["query", "sig", "geo::mix"]);
    let modes: Vec<&Value> = found["params"].as_array().expect("a list").iter().map(|param| &param["mode"]).collect();
    assert_eq!(modes, ["copy", "move", "borrow", "borrow_mut", "copy", "move", "copy", "move"]);
    assert_eq!(found["generics"], json!([{"name": "T", "bounds": ["Copy"]}, {"name": "U", "bounds": []}]));
    assert_eq!(found["returns"], "()");
    let failed = failure(&geo, &["query", "sig", "geo::Line"]);
    assert_eq!(failed, "`geo::Line` is a struct, not a function: `paco query doc` has its declaration");
}

#[test]
fn the_documentation_comes_with_its_examples() {
    let geo = Geo::new();
    geo.write(
        "shape/shape.paco",
        "module shape;\n\n/// Area of a rectangle.\n///\n/// ```\n/// let a = area(2, 3);\n/// print(a);\n/// ```\npub fn area(w: i64, h: i64) -> i64 { w * h }\n",
    );
    let found = answer(&geo, &["query", "doc", "geo/shape::area"]);
    assert_eq!(found["signature"], "pub fn area(w: i64, h: i64) -> i64");
    assert_eq!(found["examples"], json!(["let a = area(2, 3);\nprint(a);"]));
}

#[test]
fn a_documentation_comment_after_a_byte_order_mark_is_read() {
    let geo = Geo::new();
    geo.write("shape/shape.paco", "\u{feff}/// Area of a rectangle.\npub fn area(w: i64, h: i64) -> i64 { w * h }\n");
    let found = answer(&geo, &["query", "doc", "geo/shape::area"]);
    assert_eq!(found["doc"], "Area of a rectangle.");

    // Anywhere else the mark is a character like any other, and this one keeps a
    // line of a block comment from being read as documentation.
    geo.write(
        "shape/shape.paco",
        "/*\n\u{feff}/// Not documentation.\n*/ pub fn area(w: i64, h: i64) -> i64 { w * h }\n",
    );
    let found = answer(&geo, &["query", "doc", "geo/shape::area"]);
    assert_eq!(found["doc"], "");
}

#[test]
fn references_include_the_tests_and_what_the_project_uses_of_a_library() {
    let geo = Geo::new();
    geo.write(
        "shape/shape_test.paco",
        "module shape;\n\n#[test]\nfn multiplies() {\n    let mut found = Vec::new();\n    found.push(area(2, 3));\n    assert(found.len() == 1);\n}\n",
    );
    let found = answer(&geo, &["query", "refs", "geo/shape::area"]);
    let refs = found["refs"].as_array().expect("a list").iter();
    let refs: Vec<_> = refs.map(|used| (at(&used["location"]), used["in_test"] == json!(true))).collect();
    assert_eq!(refs, [("main.paco:6:20".to_string(), false), ("shape/shape_test.paco:6:16".to_string(), true)]);

    let found = answer(&geo, &["query", "refs", "Vec::push"]);
    let refs = found["refs"].as_array().expect("a list").iter();
    assert_eq!(refs.map(|used| at(&used["location"])).collect::<Vec<_>>(), ["shape/shape_test.paco:6:11"]);
}

#[test]
fn a_program_with_errors_still_answers_and_says_how_many() {
    let geo = Geo::new();
    geo.write(
        "main.paco",
        "module geo;\n\nuse geo/shape;\n\nfn main() {\n    let a = shape::area(2, 3);\n    let b: string = 1;\n    print(a);\n}\n",
    );
    let (lines, succeeded) = lines(&geo, &["query", "def", "main.paco:6:20"]);
    assert!(succeeded, "{lines:?}");
    assert_eq!((&lines[1]["path"], &lines[2]["errors"]), (&json!("geo/shape::area"), &json!(1)));
}

#[test]
fn what_is_not_there_is_an_error_that_helps() {
    let geo = Geo::new();
    let failed = failure(&geo, &["query", "def", "area"]);
    assert_eq!(failed, "nothing here has the path `area`; there is `geo/shape::area`");
    assert_eq!(failure(&geo, &["query", "def", "main.paco:99:1"]), "`main.paco` has no line 99, column 1");
    assert_eq!(failure(&geo, &["query", "def", "no.paco:1:1"]), "there is no file `no.paco`");
    assert_eq!(failure(&geo, &["query", "type", "main"]), "`main` is not a position: write `<file>:<line>:<column>`");
    // Also when the arguments themselves are wrong.
    assert!(failure(&geo, &["query", "colour", "main"]).contains("colour"));
}

#[test]
fn a_rename_writes_only_when_told_to() {
    let geo = Geo::new();
    let (main, shape) = (geo.read("main.paco"), geo.read("shape/shape.paco"));
    let found = answer(&geo, &["rename", "geo/shape::area", "surface"]);
    assert_eq!((&found["type"], &found["files"]), (&json!("rename"), &json!(2)));
    assert_eq!(found["edits"].as_array().map(Vec::len), Some(2));
    assert_eq!((geo.read("main.paco"), geo.read("shape/shape.paco")), (main.clone(), shape.clone()));

    assert_eq!(answer(&geo, &["rename", "geo/shape::area", "surface", "--write"]), found);
    assert_eq!(geo.read("main.paco"), main.replace("area", "surface"));
    assert_eq!(geo.read("shape/shape.paco"), shape.replace("fn area", "fn surface"));
    let (checked, succeeded) = lines(&geo, &["check", "--json", "main.paco"]);
    assert!(succeeded, "{checked:?}");
}

#[test]
fn a_rename_that_would_change_the_program_changes_nothing() {
    let geo = Geo::new();
    let main = geo.read("main.paco");
    let taken = failure(&geo, &["rename", "geo/shape::area", "print", "--write"]);
    assert!(taken.contains("`print` already names something"), "{taken}");
    assert!(failure(&geo, &["rename", "geo/shape::area", "2d", "--write"]).contains("not a valid name"));
    let outside = failure(&geo, &["rename", "Vec::push", "add", "--write"]);
    assert!(outside.contains("outside of this project"), "{outside}");
    assert_eq!(geo.read("main.paco"), main);
}

/// An editor and an agent get the same answer.
#[test]
fn the_language_server_and_the_queries_agree() {
    let geo = Geo::new();
    let (main, text) = (geo.file("main.paco"), geo.read("main.paco"));
    let mut client = Client::start(geo.root.path());
    client.open(&main, &text);
    for (line, column) in [(6, 9), (6, 13), (6, 20), (7, 11)] {
        let position = format!("main.paco:{line}:{column}");
        let place = answer(&geo, &["query", "def", &position])["location"].clone();
        let shown = client.at("textDocument/definition", &main, (line - 1, column - 1));
        let shown = if shown.is_array() { shown[0].clone() } else { shown };
        let start = &shown["range"]["start"];
        let from_one = |value: &Value| json!(value.as_u64().expect("a number") + 1);
        assert_eq!(
            (from_one(&start["line"]), from_one(&start["character"])),
            (place["line"].clone(), place["column"].clone())
        );
        let file = place["file"].as_str().expect("a file").replace('\\', "/");
        assert!(shown["uri"].as_str().is_some_and(|uri| uri.ends_with(&file)), "{shown} and {place}");
    }
    client.finish();
}

#[test]
fn the_todos_of_a_project_and_of_a_file() {
    let geo = Geo::new();
    let root = geo.root.path();
    std::fs::write(
        root.join("shape/shape.paco"),
        "/// Area of a rectangle.\npub fn area(w: i64, h: i64) -> i64 {\n    todo(\"multiply\")\n}\n",
    )
    .unwrap();
    std::fs::write(
        root.join("main.paco"),
        "use geo/shape;\n\nfn main() {\n    let side = 3;\n    let name: string = todo();\n    print(name);\n    \
         print(shape::area(side, 4));\n}\n",
    )
    .unwrap();

    let found = answer(&geo, &["query", "todos"]);
    let todos = found["todos"].as_array().expect("a list");
    let places: Vec<String> = todos.iter().map(|todo| at(&todo["location"])).collect();
    assert_eq!(places, ["main.paco:5:24", "shape/shape.paco:3:5"]);
    let fields = |todo: &Value| json!([todo["message"], todo["expected_type"], todo["function"]]);
    assert_eq!(fields(&todos[0]), json!([null, "string", "geo::main"]));
    assert_eq!(fields(&todos[1]), json!(["multiply", "i64", "geo/shape::area"]));

    for path in ["shape", "shape/shape.paco"] {
        assert_eq!(answer(&geo, &["query", "todos", path])["todos"], json!([todos[1]]), "{path}");
    }
    failure(&geo, &["query", "todos", "nowhere"]);
}
