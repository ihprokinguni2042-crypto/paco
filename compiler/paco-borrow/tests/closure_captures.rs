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

#[test]
fn moving_a_captured_value_out_of_a_closure_is_rejected() {
    let source = r#"
    fn take(s: string) { print(s); }
    fn main() {
        let s = "x" + "y";
        let f = || take(s);
        f();
    }
    "#;
    let message = check_source(source).expect("a closure may run more than once");
    assert!(
        message.contains("cannot move out of `s`: it is captured by a closure; borrow it or `clone()` it"),
        "{message}"
    );
    assert!(message.contains("`clone()` `s` or pass it as an argument"), "{message}");
}

#[test]
fn a_move_closure_keeps_what_it_captured() {
    let source = r#"
    fn take(s: string) { print(s); }
    fn main() {
        let s = "x" + "y";
        spawn_blocking(move || take(s));
    }
    "#;
    let message = check_source(source).expect("a closure may run more than once");
    assert!(message.contains("PACO-E0504"), "{message}");
}

#[test]
fn a_closure_changes_the_local_it_captured() {
    let source = r#"
    struct Log {
        n: i64,

        fn push(&mut self, x: i64) { self.n = self.n + x; }
    }
    fn add(log: &mut Log) { log.push(1); }
    fn main() {
        let mut n = 0;
        let bump = || n = n + 1;
        bump();
        print(n);
        let mut log = Log { n: 0 };
        let write = |x: i64| log.push(x);
        write(1);
        print(log.n);
        let mut other = Log { n: 0 };
        let grow = || add(&mut other);
        grow();
        print(other.n);
    }
    "#;
    assert_eq!(check_source(source), None);
}

#[test]
fn a_local_is_locked_while_a_closure_that_changes_it_is_live() {
    let source = r#"
    fn main() {
        let mut n = 0;
        let bump = || n = n + 1;
        n = 5;
        bump();
    }
    "#;
    let message = check_source(source).expect("`bump` still holds `n`");
    assert!(message.contains("PACO-E0607"), "{message}");
}

#[test]
fn a_closure_that_borrows_a_local_does_not_outlive_it() {
    let source = r#"
    fn main() {
        let read = {
            let s = "x" + "y";
            || print(s)
        };
        read();
    }
    "#;
    let message = check_source(source).expect("`s` dies with its block");
    assert!(message.contains("PACO-E0601"), "{message}");
}
