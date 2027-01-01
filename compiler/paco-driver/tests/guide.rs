use std::path::Path;
use std::process::{Command, Output};

const TOPICS: [&str; 12] = [
    "syntax",
    "ownership",
    "errors",
    "traits",
    "closures",
    "concurrency",
    "modules",
    "testing",
    "stdlib",
    "comptime",
    "tensors",
    "ffi",
];

/// `paco <args>` run in `dir`, which is no project.
fn paco(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_paco")).args(args).current_dir(dir).output().expect("paco should start")
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

/// The guide's page for `topic`, or its overview.
fn page(dir: &Path, topic: Option<&str>) -> String {
    let args: Vec<&str> = ["guide"].into_iter().chain(topic).collect();
    let output = paco(dir, &args);
    assert!(output.status.success(), "{args:?}: {}", text(&output.stderr));
    text(&output.stdout)
}

#[test]
fn the_overview_lists_every_topic_and_every_page_fits_its_limit() {
    let dir = tempfile::tempdir().expect("a scratch directory");
    let overview = page(dir.path(), None);
    assert!(overview.len() <= 6 * 1024, "the overview has {} bytes", overview.len());
    for topic in TOPICS {
        assert!(overview.lines().any(|line| line.split_whitespace().next() == Some(topic)), "{topic}: {overview}");
        let topic_page = page(dir.path(), Some(topic));
        assert!(topic_page.len() <= 12 * 1024, "{topic} has {} bytes", topic_page.len());
    }
}

#[test]
fn every_page_of_the_guide_directory_is_a_topic() {
    let pages = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../docs/guide");
    for entry in std::fs::read_dir(pages).expect("docs/guide should exist") {
        let path = entry.expect("a directory entry").path();
        let name = path.file_stem().expect("a file name").to_string_lossy().into_owned();
        assert!(name == "overview" || TOPICS.contains(&name.as_str()), "`paco guide` doesn't print {name}");
    }
}

#[test]
fn an_unknown_topic_fails_and_names_the_valid_ones() {
    let dir = tempfile::tempdir().expect("a scratch directory");
    let output = paco(dir.path(), &["guide", "nope"]);
    assert_eq!(output.status.code(), Some(1));
    let error = text(&output.stderr);
    assert!(TOPICS.iter().all(|topic| error.contains(topic)), "{error}");
}

#[test]
fn json_carries_the_same_text_and_the_overview_its_topics() {
    let dir = tempfile::tempdir().expect("a scratch directory");
    let object = |args: &[&str]| -> serde_json::Value {
        let stdout = text(&paco(dir.path(), args).stdout);
        let line = stdout.lines().find(|line| line.contains(r#""type":"guide""#)).expect("a guide object");
        serde_json::from_str(line).expect("JSON")
    };
    let overview = object(&["guide", "--json"]);
    assert_eq!((&overview["type"], &overview["topic"]), (&"guide".into(), &"overview".into()));
    assert_eq!(overview["text"], page(dir.path(), None));
    let topics = overview["topics"].as_array().expect("the topics");
    assert!(topics.iter().map(|topic| &topic["name"]).eq(TOPICS.iter()), "{topics:?}");
    assert!(topics.iter().all(|topic| topic["summary"].as_str().is_some_and(|summary| !summary.is_empty())));

    let errors = object(&["guide", "errors", "--json"]);
    assert_eq!((&errors["type"], &errors["topic"]), (&"guide".into(), &"errors".into()));
    assert_eq!(errors["text"], page(dir.path(), Some("errors")));
    assert!(errors.get("topics").is_none(), "{errors}");
}

/// A fenced `paco` block, and the code its info string says `paco check` gives.
struct Example {
    line: usize,
    code: Option<String>,
    fails: bool,
    source: String,
}

fn examples(page: &str) -> Vec<Example> {
    let mut found = Vec::new();
    let mut lines = page.lines().enumerate();
    while let Some((index, line)) = lines.next() {
        let Some(info) = line.strip_prefix("```") else { continue };
        let source: String =
            lines.by_ref().map(|(_, line)| line).take_while(|line| *line != "```").flat_map(|l| [l, "\n"]).collect();
        let (code, fails) = match info.split_once('=') {
            None if info == "paco" => (None, false),
            Some(("paco,error", code)) => (Some(format!("PACO-{code}")), true),
            Some(("paco,warning", code)) => (Some(format!("PACO-{code}")), false),
            _ if info.starts_with("paco") => panic!("line {}: `{info}`", index + 1),
            _ => continue,
        };
        found.push(Example { line: index + 1, code, fails, source });
    }
    found
}

/// Every example of `topic` compiles without a warning, or has exactly the
/// error or the warning it names.
fn check_examples(topic: Option<&str>) {
    let dir = tempfile::tempdir().expect("a scratch directory");
    let name = topic.unwrap_or("overview");
    for Example { line, code, fails, source } in examples(&page(dir.path(), topic)) {
        let is_test = source.contains("#[test]") || source.contains("#[bench]");
        let example = dir.path().join(line.to_string());
        std::fs::create_dir(&example).expect("a directory for the example");
        std::fs::write(example.join(if is_test { "main_test.paco" } else { "main.paco" }), &source)
            .expect("write the example");
        let output = paco(&example, &["check", "--json", if is_test { "main_test.paco" } else { "main.paco" }]);
        let stdout = text(&output.stdout);
        let codes: std::collections::BTreeSet<String> = stdout
            .lines()
            .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
            .filter_map(|object| object["code"].as_str().map(str::to_string))
            .collect();
        assert!(codes.iter().eq(code.iter()), "{name}, line {line}: expected {code:?}\n{stdout}{source}");
        assert_eq!(output.status.success(), !fails, "{name}, line {line}\n{stdout}{source}");
    }
}

#[test]
fn the_examples_of_the_overview_and_the_basics_check() {
    [None, Some("syntax"), Some("ownership"), Some("errors")].into_iter().for_each(check_examples);
}

#[test]
fn the_examples_about_traits_closures_and_tasks_check() {
    ["traits", "closures", "concurrency"].into_iter().map(Some).for_each(check_examples);
}

#[test]
fn the_examples_about_projects_and_the_library_check() {
    ["modules", "testing", "stdlib"].into_iter().map(Some).for_each(check_examples);
}

#[test]
fn the_examples_about_comptime_tensors_and_c_check() {
    ["comptime", "tensors", "ffi"].into_iter().map(Some).for_each(check_examples);
}
