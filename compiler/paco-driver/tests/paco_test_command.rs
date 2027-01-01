use std::fs;

use clap::Parser;
use paco_driver::{Cli, run};

use crate::scratch;

/// unit-testing task 5.1: discovery finds every `_test.paco` file in the
/// project (both a `src/`-style colocated one and a `tests/`-located one),
/// and does not touch a `_test.paco` file that sits outside the project
/// directory entirely.
#[test]
fn discovery_finds_every_test_file_in_the_project_and_nothing_outside_it() {
    let dir = scratch::dir("discovery");
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::create_dir_all(dir.join("tests")).unwrap();
    fs::write(dir.join("src/amount.paco"), "pub fn value() -> i64 { 1 }\n").unwrap();
    fs::write(
        dir.join("src/amount_test.paco"),
        "use stdlib::test;\n\n#[test]\nfn colocated_case() {\n    test::assert_eq(value(), 1, \"m\");\n}\n",
    )
    .unwrap();
    fs::write(
        dir.join("tests/integration_test.paco"),
        "use src::amount;\n\n#[test]\nfn integration_case() {\n    if amount::value() != 1 {\n        panic(\"bad\");\n    }\n}\n",
    )
    .unwrap();

    // A `_test.paco` file that sits entirely outside this project's own
    // directory: if discovery ever reached it, its distinct, impossible-to-
    // pass assertion would show up in the report below.
    let outside = scratch::dir("discovery_outside");
    fs::write(outside.join("rogue_test.paco"), "#[test]\nfn rogue() {\n    panic(\"should never run\");\n}\n").unwrap();

    let cli = Cli::try_parse_from(["paco", "test", dir.to_str().unwrap()]).unwrap();
    let output = run(cli).unwrap_or_else(|error| panic!("expected every test to pass: {error}"));

    assert!(output.stdout.contains("colocated_case"), "{}", output.stdout);
    assert!(output.stdout.contains("integration_case"), "{}", output.stdout);
    assert!(!output.stdout.contains("rogue"), "{}", output.stdout);
    assert!(output.stdout.contains("2 passed; 0 failed"), "{}", output.stdout);
}

/// unit-testing task 5.2 / spec scenario "One panicking test does not stop
/// the others from running": three `#[test]` functions, one panics, all
/// three are still reported, the panicking one as a failure.
#[test]
fn a_panicking_test_does_not_stop_its_siblings_from_being_reported() {
    let dir = scratch::dir("panic_siblings");
    fs::write(
        dir.join("three_test.paco"),
        r#"#[test]
fn first() {
}

#[test]
fn second() {
    panic("boom");
}

#[test]
fn third() {
}
"#,
    )
    .unwrap();

    let cli = Cli::try_parse_from(["paco", "test", dir.to_str().unwrap()]).unwrap();
    let error = run(cli).unwrap_err();

    assert!(error.contains("first ... ok"), "{error}");
    assert!(error.contains("second ... FAILED"), "{error}");
    assert!(error.contains("third ... ok"), "{error}");
    assert!(error.contains("boom"), "{error}");
    assert!(error.contains("2 passed; 1 failed"), "{error}");
}

/// unit-testing task 5.3: exact reported counts and a non-zero exit
/// (surfaced here as `run`'s `Err`, the same convention `paco run` already
/// uses for a nonzero program exit) for a fixture with a known pass/fail
/// mix, plus the failing test's panic message shown.
#[test]
fn reports_exact_counts_and_the_failing_panic_message_and_fails_the_command() {
    let dir = scratch::dir("counts");
    fs::write(
        dir.join("mix_test.paco"),
        r#"use stdlib::test;

#[test]
fn passes() {
    test::assert_eq(1, 1, "ok");
}

#[test]
fn fails() {
    test::assert_eq(1, 2, "one is not two");
}
"#,
    )
    .unwrap();

    let cli = Cli::try_parse_from(["paco", "test", dir.to_str().unwrap()]).unwrap();
    let error = run(cli).unwrap_err();

    assert!(error.contains("running 2 tests"), "{error}");
    assert!(error.contains("fails ... FAILED"), "{error}");
    assert!(error.contains("passes ... ok"), "{error}");
    assert!(error.contains("one is not two"), "{error}");
    assert!(error.contains("test result: FAILED. 1 passed; 1 failed"), "{error}");
}

/// unit-testing task 5.3, the passing half: a project where every test
/// passes reports zero failures and succeeds (`run` returns `Ok`).
#[test]
fn a_project_where_every_test_passes_succeeds_with_zero_failures() {
    let dir = scratch::dir("all_pass");
    fs::write(dir.join("ok_test.paco"), "#[test]\nfn works() {\n}\n").unwrap();

    let cli = Cli::try_parse_from(["paco", "test", dir.to_str().unwrap()]).unwrap();
    let output = run(cli).unwrap_or_else(|error| panic!("expected success: {error}"));

    assert!(output.stdout.contains("test result: ok. 1 passed; 0 failed"), "{}", output.stdout);
}

/// unit-testing task 5.4 / spec scenario "Filtering by name": only test
/// functions whose name contains the given substring run.
#[test]
fn filtering_by_name_substring_only_runs_matching_test_functions() {
    let dir = scratch::dir("filter");
    fs::write(
        dir.join("many_test.paco"),
        r#"#[test]
fn alpha_case() {
}

#[test]
fn beta_case() {
    panic("beta should never run when filtered out");
}
"#,
    )
    .unwrap();

    let cli = Cli::try_parse_from(["paco", "test", dir.to_str().unwrap(), "alpha"]).unwrap();
    let output = run(cli).unwrap_or_else(|error| panic!("expected only the matching test to run: {error}"));

    assert!(output.stdout.contains("running 1 test\n"), "{}", output.stdout);
    assert!(output.stdout.contains("alpha_case"), "{}", output.stdout);
    assert!(!output.stdout.contains("beta_case"), "{}", output.stdout);
}

/// unit-testing task 5.5: `paco test` wired end-to-end through
/// `Commands::Test`, on a real fixture project, on both `paco build`'s
/// backends (skipped for LLVM in a build without the `llvm` feature).
#[test]
fn wired_end_to_end_on_a_real_fixture_project_on_both_backends() {
    let dir = scratch::dir("wired");
    fs::write(
        dir.join("wired_test.paco"),
        "use stdlib::test;\n\n#[test]\nfn check() {\n    test::assert_eq(1 + 1, 2, \"m\");\n}\n",
    )
    .unwrap();

    let cranelift = Cli::try_parse_from(["paco", "test", dir.to_str().unwrap()]).unwrap();
    let cranelift_output = run(cranelift).unwrap_or_else(|error| panic!("cranelift `paco test` failed: {error}"));
    assert!(cranelift_output.stdout.contains("test result: ok. 1 passed; 0 failed"), "{}", cranelift_output.stdout);

    if cfg!(feature = "llvm") {
        let llvm = Cli::try_parse_from(["paco", "test", "--backend", "llvm", dir.to_str().unwrap()]).unwrap();
        let llvm_output = run(llvm).unwrap_or_else(|error| panic!("llvm `paco test` failed: {error}"));
        assert!(llvm_output.stdout.contains("test result: ok. 1 passed; 0 failed"), "{}", llvm_output.stdout);
    }
}

/// unit-testing task 4.1's own visibility rule, exercised for the first
/// time through `paco test` itself (not just `check_program_at` directly):
/// a `tests/`-located test file calling a private project function gets
/// the same visibility error an external consumer would, not success.
#[test]
fn a_tests_directory_file_calling_a_private_function_is_a_visibility_error() {
    let dir = scratch::dir("tests_visibility");
    fs::create_dir_all(dir.join("tests")).unwrap();
    fs::write(dir.join("amount.paco"), "fn helper() -> i64 { 1 }\n").unwrap();
    fs::write(
        dir.join("tests/checkout_test.paco"),
        "use amount;\n\n#[test]\nfn calls_private() {\n    print(amount::helper());\n}\n",
    )
    .unwrap();

    let cli = Cli::try_parse_from(["paco", "test", dir.to_str().unwrap()]).unwrap();
    let error = run(cli).unwrap_err();

    assert!(error.contains("PACO-E0333"), "{error}");
}

/// Section 6 smoke-test fixture (`src/foo.paco` + `src/foo_test.paco` +
/// `tests/bar_test.paco`): a project that actually organizes its own code
/// under a `src/` directory (rather than flat at the project root, which
/// `a_tests_directory_file_calling_a_private_function_is_a_visibility_error`
/// above already covers), exercised together: a colocated test seeing a
/// private item, and an integration test limited to `pub` items reached
/// through an ordinary qualified path (`use src::foo;` — `tests/`-located
/// `use` resolution is rooted at the project directory, so a nested `src/`
/// subdirectory is just an ordinary Plain-path segment, matching
/// `discovery_finds_every_test_file_in_the_project_and_nothing_outside_it`'s
/// own `use src::amount;` above — no special-casing of the name `src`).
#[test]
fn a_project_using_a_src_directory_resolves_tests_use_paths_through_it() {
    let dir = scratch::dir("src_dir");
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::create_dir_all(dir.join("tests")).unwrap();
    fs::write(
        dir.join("src/foo.paco"),
        "pub fn add(a: i64, b: i64) -> i64 {\n    a + b\n}\n\nfn secret() -> i64 {\n    99\n}\n",
    )
    .unwrap();
    fs::write(
        dir.join("src/foo_test.paco"),
        "use stdlib::test;\n\n#[test]\nfn sees_private_secret() {\n    test::assert_eq(secret(), 99, \"colocated sees private fn\");\n}\n",
    )
    .unwrap();
    fs::write(
        dir.join("tests/bar_test.paco"),
        "use src::foo;\n\n#[test]\nfn uses_only_pub_items() {\n    if foo::add(10, 20) != 30 {\n        panic(\"integration test failed\");\n    }\n}\n",
    )
    .unwrap();

    let cli = Cli::try_parse_from(["paco", "test", dir.to_str().unwrap()]).unwrap();
    let output = run(cli).unwrap_or_else(|error| panic!("expected both tests to pass: {error}"));

    assert!(output.stdout.contains("sees_private_secret"), "{}", output.stdout);
    assert!(output.stdout.contains("uses_only_pub_items"), "{}", output.stdout);
    assert!(output.stdout.contains("2 passed; 0 failed"), "{}", output.stdout);
}

const BENCH_AND_TEST: &str = r#"fn work() -> i64 {
    6 * 7
}

#[test]
fn a_test() {
    if work() != 42 {
        panic("bad");
    }
}

#[bench]
fn a_bench(b: &mut Bencher) {
    b.iter(|| work())
}
"#;

/// `paco test --bench` runs only the `#[bench]` functions, each reported
/// with its time per iteration; plain `paco test` runs only the `#[test]`
/// ones, and still compiles the benchmark with `Bencher` in scope.
#[test]
fn bench_flag_runs_only_benchmarks_and_plain_test_only_tests() {
    let dir = scratch::dir("bench_and_test");
    fs::write(dir.join("work_test.paco"), BENCH_AND_TEST).unwrap();

    let cli = Cli::try_parse_from(["paco", "test", "--bench", dir.to_str().unwrap()]).unwrap();
    let benched = run(cli).unwrap_or_else(|error| panic!("expected the benchmark to pass: {error}"));
    assert!(benched.stdout.starts_with("running 1 benchmark\n"), "{}", benched.stdout);
    let line = benched.stdout.lines().find(|line| line.starts_with("bench work_test.paco::a_bench ... ")).unwrap();
    let measured = line.trim_start_matches("bench work_test.paco::a_bench ... ");
    let (per_iteration, iterations) = measured.split_once(" ns/iter (").expect(line);
    assert!(per_iteration.parse::<u64>().is_ok(), "{line}");
    assert!(iterations.trim_end_matches(" iterations)").parse::<u64>().is_ok_and(|n| n >= 1), "{line}");
    assert!(!benched.stdout.contains("a_test"), "{}", benched.stdout);

    let cli = Cli::try_parse_from(["paco", "test", dir.to_str().unwrap()]).unwrap();
    let tested = run(cli).unwrap_or_else(|error| panic!("expected the test to pass: {error}"));
    assert!(tested.stdout.contains("test work_test.paco::a_test ... ok"), "{}", tested.stdout);
    assert!(tested.stdout.contains("1 passed; 0 failed"), "{}", tested.stdout);
    assert!(!tested.stdout.contains("a_bench"), "{}", tested.stdout);
}

/// A benchmark that panics, or never calls `b.iter`, is reported as a
/// failure without stopping the benchmarks after it.
#[test]
fn a_failing_benchmark_does_not_stop_the_next_one() {
    let dir = scratch::dir("bench_failures");
    fs::write(
        dir.join("benches_test.paco"),
        r#"#[bench]
fn a_panics(b: &mut Bencher) {
    panic("boom");
}

#[bench]
fn b_never_iterates(b: &mut Bencher) {
}

#[bench]
fn c_measures(b: &mut Bencher) {
    b.iter(|| 1 + 1)
}
"#,
    )
    .unwrap();

    let cli = Cli::try_parse_from(["paco", "test", "--bench", dir.to_str().unwrap()]).unwrap();
    let error = run(cli).unwrap_err();

    assert!(error.contains("a_panics ... FAILED"), "{error}");
    assert!(error.contains("boom"), "{error}");
    assert!(error.contains("b_never_iterates ... FAILED"), "{error}");
    assert!(error.contains("the benchmark never called `b.iter`"), "{error}");
    assert!(error.contains("c_measures ... ") && error.contains(" ns/iter ("), "{error}");
    assert!(error.contains("1 passed; 2 failed"), "{error}");
}

/// `#[should_panic]` inverts a test's outcome: it passes when its task
/// panics and fails, saying so, when it returns.
#[test]
fn a_should_panic_test_passes_only_when_it_panics() {
    let dir = scratch::dir("should_panic");
    fs::write(
        dir.join("div_test.paco"),
        r#"fn divide(a: i64, b: i64) -> i64 {
    a / b
}

#[test]
#[should_panic]
fn panics_as_expected() {
    let _ = divide(1, 0);
}

#[test]
#[should_panic]
fn never_panics() {
    let _ = divide(4, 2);
}
"#,
    )
    .unwrap();

    let cli = Cli::try_parse_from(["paco", "test", dir.to_str().unwrap()]).unwrap();
    let error = run(cli).unwrap_err();

    assert!(error.contains("panics_as_expected ... ok"), "{error}");
    assert!(error.contains("never_panics ... FAILED"), "{error}");
    assert!(error.contains("returned without panicking, but it is tagged `#[should_panic]`"), "{error}");
    assert!(error.contains("1 passed; 1 failed"), "{error}");
}

/// Spec §12's example, as written there, passes.
#[test]
fn the_spec_test_example_passes() {
    let dir = scratch::dir("spec_example");
    fs::write(
        dir.join("math_test.paco"),
        r#"use stdlib::test;

fn add(a: i64, b: i64) -> i64 {
    a + b
}

fn divide(a: i64, b: i64) -> i64 {
    a / b
}

#[test]
fn tests_add() {
    test::assert_eq(add(2, 3), 5)
}

#[test]
#[should_panic]
fn tests_divide_by_zero() {
    let _ = divide(1, 0);
}
"#,
    )
    .unwrap();

    let cli = Cli::try_parse_from(["paco", "test", dir.to_str().unwrap()]).unwrap();
    let output = run(cli).unwrap_or_else(|error| panic!("expected both tests to pass: {error}"));

    assert!(output.stdout.contains("test result: ok. 2 passed; 0 failed"), "{}", output.stdout);
}

/// Writes `files` into a fresh project and runs `paco test` on `target` in it.
fn test_project(name: &str, files: &[(&str, &str)], target: &str) -> Result<String, String> {
    let dir = scratch::dir(name);
    for (path, source) in files {
        let path = dir.join(path);
        fs::create_dir_all(path.parent().expect("a file has a directory")).expect("create the directory");
        fs::write(path, source).expect("write the file");
    }
    let target = dir.join(target);
    run(Cli::try_parse_from(["paco", "test", target.to_str().expect("a UTF-8 path")]).expect("valid arguments"))
        .map(|output| output.stdout)
}

/// `paco test` with a path that does not exist fails with an error naming
/// the path as it was typed, and runs no test of the directory around it.
#[test]
fn a_missing_path_is_an_error_naming_it() {
    let dir = scratch::dir("missing_path");
    fs::write(dir.join("a_test.paco"), "#[test]\nfn works() {}\n").unwrap();

    for missing in [dir.join("typo"), dir.join("missing/a_test.paco")] {
        let missing = missing.to_str().expect("a UTF-8 path");
        let cli = Cli::try_parse_from(["paco", "test", missing]).expect("valid arguments");
        let error = run(cli).expect_err("a missing path is refused");
        assert!(error.contains(&format!("`{missing}`")), "{error}");
        assert!(!error.contains("running"), "{error}");
    }

    // A flag or a filter after the path doesn't change which argument is
    // the path.
    let missing = dir.join("typo");
    let missing = missing.to_str().expect("a UTF-8 path");
    for extra in ["--bench", "works"] {
        let cli = Cli::try_parse_from(["paco", "test", missing, extra]).expect("valid arguments");
        let error = run(cli).expect_err("a missing path is refused");
        assert!(error.contains(&format!("`{missing}`")), "{error}");
    }
}

const MAIN: &str = "module demo;\n\nfn double(x: i64) -> i64 { x * 2 }\n\nfn main() { print(double(1)) }\n";

#[test]
fn a_test_next_to_the_programs_main_sees_its_functions() {
    let case = "module demo;\n\nuse stdlib::test;\n\n#[test]\nfn doubles() { test::assert_eq(double(2), 4, \"d\"); }\n\n\
                #[test]\nfn runs_the_program() { main() }\n";
    let bench = "module demo;\n\n#[bench]\nfn doubling(b: &mut Bencher) { b.iter(|| double(2)) }\n";
    for (name, manifest) in [("main_lone", None), ("main_project", Some(("paco.mod", "module = \"demo\"\n")))] {
        let mut files = vec![("main.paco", MAIN), ("main_test.paco", case)];
        files.extend(manifest);
        let output = test_project(name, &files, "").unwrap_or_else(|error| panic!("{name}: {error}"));
        assert!(output.contains("2 passed; 0 failed"), "{name}: {output}");
    }
    let dir = scratch::dir("main_bench");
    fs::write(dir.join("main.paco"), MAIN).unwrap();
    fs::write(dir.join("main_test.paco"), bench).unwrap();
    let cli = Cli::try_parse_from(["paco", "test", "--bench", dir.to_str().unwrap()]).unwrap();
    let output = run(cli).unwrap_or_else(|error| panic!("{error}"));
    assert!(output.stdout.contains("1 passed; 0 failed"), "{}", output.stdout);
}

#[test]
fn a_test_in_a_project_is_compiled_with_its_whole_module() {
    let files = [
        ("paco.mod", "module = \"demo\"\n"),
        ("main.paco", MAIN),
        ("doubles_test.paco", "module demo;\n\n#[test]\nfn doubles() { if double(2) != 4 { panic(\"d\") } }\n"),
        ("util/twice.paco", "module util;\n\npub fn twice(x: i64) -> i64 { helper(x) }\n"),
        ("util/helper.paco", "module util;\n\nuse demo/other;\n\nfn helper(x: i64) -> i64 { x * other::two() }\n"),
        ("util/stranger.paco", "module stranger;\n\nfn helper(x: i64) -> i64 { x }\n"),
        ("util/twice_test.paco", "module util;\n\n#[test]\nfn t() { if twice(helper(1)) != 4 { panic(\"t\") } }\n"),
        ("other/two.paco", "module other;\n\npub fn two() -> i64 { 2 }\n"),
    ];
    let output = test_project("whole_module", &files, "").unwrap_or_else(|error| panic!("{error}"));
    assert!(output.contains("2 passed; 0 failed"), "{output}");
    let output = test_project("whole_module_dir", &files, "util").unwrap_or_else(|error| panic!("{error}"));
    assert!(output.contains("1 passed; 0 failed"), "{output}");
}

#[test]
fn a_test_outside_a_project_is_compiled_with_its_own_file_only() {
    let files = [
        ("a.paco", "module demo;\n\nfn value() -> i64 { 1 }\n"),
        ("b.paco", "module demo;\n\nfn value() -> i64 { 2 }\n"),
        ("a_test.paco", "module demo;\n\n#[test]\nfn t() { if value() != 1 { panic(\"t\") } }\n"),
    ];
    let output = test_project("lone_module", &files, "").unwrap_or_else(|error| panic!("{error}"));
    assert!(output.contains("1 passed; 0 failed"), "{output}");
}

/// A test under `tests/` is an integration test whatever `paco test` was
/// asked to look at, and the project it belongs to is the closest `paco.mod`.
#[test]
fn a_test_under_tests_is_found_by_its_file_and_by_its_directory() {
    let dir = scratch::dir("tests_by_path");
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::create_dir_all(dir.join("tests")).unwrap();
    fs::write(dir.join("paco.mod"), "module = \"demo\"\n").unwrap();
    fs::write(dir.join("src/foo.paco"), "module src;\n\npub fn one() -> i64 {\n    1\n}\n").unwrap();
    fs::write(
        dir.join("tests/bar_test.paco"),
        "module tests;\n\nuse src::foo;\n\n#[test]\nfn uses_pub() {\n    if foo::one() != 1 {\n        panic(\"bad\");\n    }\n}\n",
    )
    .unwrap();

    for path in ["", "tests", "tests/bar_test.paco"] {
        let cli = Cli::try_parse_from(["paco", "test", dir.join(path).to_str().unwrap()]).unwrap();
        let output = run(cli).unwrap_or_else(|error| panic!("`{path}`: {error}"));
        assert!(output.stdout.contains("1 passed; 0 failed"), "`{path}`: {}", output.stdout);
    }

    let output = std::process::Command::new(env!("CARGO_BIN_EXE_paco"))
        .args(["test", "bar_test.paco"])
        .current_dir(dir.join("tests"))
        .output()
        .unwrap();
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
}

/// A `#[test]` or `#[bench]` with the wrong signature is reported at the
/// function, in its own file, and not at the call in the generated entry.
#[test]
fn a_wrong_test_or_bench_signature_is_reported_at_the_function() {
    let cases = [
        ("test_with_parameter", "test", "fn a(x: i64) {}", "fn a()"),
        ("bench_without_parameter", "bench", "fn a() {}", "fn a(b: &mut Bencher)"),
        ("bench_with_other_parameter", "bench", "fn a(x: i64) {}", "fn a(b: &mut Bencher)"),
    ];
    for (name, attribute, function, expected) in cases {
        let dir = scratch::dir(name);
        let file = dir.join("a_test.paco");
        fs::write(&file, format!("module demo;\n\n#[{attribute}]\n{function}\n")).unwrap();

        for json in [false, true] {
            let mut command = std::process::Command::new(env!("CARGO_BIN_EXE_paco"));
            command.arg("test").arg(&file);
            if attribute == "bench" {
                command.arg("--bench");
            }
            if json {
                command.arg("--json");
            }
            let output = command.output().unwrap();
            let text =
                format!("{}{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));

            assert!(!output.status.success(), "{name}: {text}");
            assert!(!text.contains("<paco test main>"), "{name}: {text}");
            assert!(text.contains("PACO-E0305"), "{name}: {text}");
            assert!(text.contains(expected), "{name}: {text}");
            assert!(text.contains("a_test.paco"), "{name}: {text}");
            let line = if json { "\"line\":4" } else { "a_test.paco:4:" };
            assert!(text.contains(line), "{name}: {text}");
        }
    }
}

/// Every spelling the type checker reads as `Bencher`: bare, through `core`
/// or an alias of it, and with or without an empty argument list.
#[test]
fn a_bench_may_spell_bencher_any_way_that_names_it() {
    let dir = scratch::dir("bencher_spellings");
    let source: String = ["Bencher", "Bencher<>", "core::Bencher", "core::Bencher<>"]
        .iter()
        .enumerate()
        .map(|(index, ty)| format!("#[bench]\nfn spelling_{index}(b: &mut {ty}) {{\n    b.iter(|| 1);\n}}\n\n"))
        .collect();
    fs::write(dir.join("a_test.paco"), source).unwrap();
    // The alias takes the name `core` away, so it needs a file of its own.
    let aliased = "use stdlib::core as c;\n\n#[bench]\nfn aliased(b: &mut c::Bencher) {\n    b.iter(|| 1);\n}\n";
    fs::write(dir.join("b_test.paco"), aliased).unwrap();

    let cli = Cli::try_parse_from(["paco", "test", "--bench", dir.to_str().unwrap()]).unwrap();
    let output = run(cli).unwrap_or_else(|error| panic!("{error}"));

    assert!(output.stdout.contains("5 passed; 0 failed"), "{}", output.stdout);
}
