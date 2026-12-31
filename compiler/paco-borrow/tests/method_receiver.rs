use paco_borrow::check_module;
use paco_diag::Reporter;
use paco_span::SourceMap;
use paco_syntax::{lex::lex, parse::parse_module};

fn check_source(source: &str) -> Option<String> {
    let mut sources = SourceMap::new();
    let file = sources.add_file("main.paco", source);
    let mut reporter = Reporter::new();
    let tokens = lex(sources.source(file).expect("source map should hold the file just added"), file, &mut reporter);
    let module = parse_module(&tokens, &mut reporter).expect("source should parse");
    check_module(&module, &mut reporter).is_err().then(|| reporter.emit_to_string(&sources))
}

/// `Wrap::take` returns `T`, so only the type checker knows `c` is a `Counter`.
const COUNTER: &str = r#"
    struct Counter {
        value: i64,

        fn get(&self) -> i64 { self.value }
        fn bump(&mut self) { self.value = self.value + 1; }
    }
    struct Wrap<T> {
        value: T,

        fn take(self) -> T { self.value }
    }
"#;

#[test]
fn a_shared_method_call_on_a_local_typed_only_by_the_checker_borrows_it() {
    let source = format!(
        "{COUNTER}
    fn main() {{
        let c = Wrap {{ value: Counter {{ value: 1 }} }}.take();
        print(c.get());
        print(c.get());
    }}
    "
    );
    assert_eq!(check_source(&source), None);
}

#[test]
fn a_mutable_method_call_on_such_a_local_is_still_a_mutable_borrow() {
    let source = format!(
        "{COUNTER}
    fn main() {{
        let mut c = Wrap {{ value: Counter {{ value: 1 }} }}.take();
        let r = &c;
        c.bump();
        print(r.value);
    }}
    "
    );
    let error = check_source(&source).expect("expected a borrow conflict");
    assert!(!error.contains("PACO-E0501"), "{error}");
    assert!(error.contains("`c`"), "{error}");
}

/// Each call or operator asks for the type of everything before it. Asking
/// twice doubles the work at each one, and this never ends.
#[test]
fn a_long_chain_of_calls_or_operators_is_checked_at_once() {
    let source = format!(
        "
    struct Sum {{
        value: i64,

        fn plus(self, other: i64) -> Sum {{ Sum {{ value: self.value + other }} }}
        fn add(self, other: Sum) -> Sum {{ Sum {{ value: self.value + other.value }} }}
    }}
    fn main() {{
        let called = Sum {{ value: 0 }}{};
        let added = called{};
        print(added.value);
    }}
    ",
        ".plus(1)".repeat(200),
        " + Sum { value: 1 }".repeat(200)
    );
    assert_eq!(check_source(&source), None);
}
