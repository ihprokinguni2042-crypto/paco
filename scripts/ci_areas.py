#!/usr/bin/env python3
"""Chooses what `.github/workflows/ci.yml` runs from the files a pull request changes.

    git diff --name-only --no-renames HEAD^1 HEAD | scripts/ci_areas.py
    scripts/ci_areas.py --all <runner image ...>   main, and runs started by hand; `all` is every image
    scripts/ci_areas.py --check                    the rules still name tests that exist

Prints `matrix`, `fmt` and `deny` for $GITHUB_OUTPUT; an empty `matrix` is no compiler job.
A file that no rule names runs everything.
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LLVM = {"os": "ubuntu-latest", "experimental": False, "full": True, "llvm": True}
ROWS = [
    {"os": "ubuntu-latest", "experimental": False, "full": True},
    LLVM,
    {**LLVM, "only": "conformance"},
    {**LLVM, "only": "leaks and qemu"},
    {"os": "ubuntu-24.04-arm", "experimental": False, "full": False},
    {"os": "macos-latest", "experimental": False, "full": False},
    {"os": "windows-latest", "experimental": False, "full": False},
]
EVERYTHING = None

# The first rule that matches a path gives the tests that read it, by the names `cargo test` takes.
# They run in one job, with LLVM, so on both backends. No tests: at most `docs` reads the file.
RULES = [
    (r"docs/guide/", ["guide::"]),
    (r"docs/diagnostics/registry\.toml$", ["every_emitted_code_is_registered", "cli::explain"]),
    (r"selfhost/|compiler/paco-driver/tests/selfhost/", ["selfhost::"]),
    (r"(docs|editors|\.claude|\.github/ISSUE_TEMPLATE|compiler/fuzz|tests/scratch|scripts/bench)/", []),
    (r"[^/]+\.md$|LICENSE$|\.gitignore$", []),
    (r"\.github/(pull_request_template\.md|workflows/(fuzz|release)\.yml)$", []),
    (r"scripts/(check_\w+\.py|compiler_names_allowlist\.txt|bench_run_latency\.sh|build-llvm\.sh)$", []),
    (r"(compiler|runtime|stdlib|tests)/", EVERYTHING),
]
FMT = re.compile(r".*\.rs$|rustfmt\.toml$|rust-toolchain\.toml$")
DENY = re.compile(r".*Cargo\.(toml|lock)$|deny\.toml$")


def choose(paths):
    """The rows of the matrix, and whether `fmt` and `deny` run."""
    rules = [next((tests for rule, tests in RULES if re.match(rule, path)), "unknown") for path in paths]
    if not rules or "unknown" in rules:
        return ROWS, True, True
    fmt, deny = (any(map(pattern.match, paths)) for pattern in (FMT, DENY))
    if EVERYTHING in rules:
        return ROWS, fmt, deny
    tests = " ".join(sorted({test for rule in rules for test in rule}))
    return [{**LLVM, "only": tests, "tests": tests}] if tests else [], fmt, deny


def check():
    whole = (ROWS, True, True)
    assert choose([]) == choose(["new-folder/file"]) == choose(["README.md", ".github/workflows/ci.yml"]) == whole
    assert choose(["scripts/ci_areas.py"]) == choose(["scripts/dist.sh"]) == whole
    assert choose(["docs/design/spec.md", "editors/vscode/package.json", "README.md"]) == ([], False, False)
    assert choose(["stdlib/core/vec.paco", "selfhost/main.paco"]) == (ROWS, False, False)
    assert choose(["runtime/Cargo.lock", "compiler/paco-mir/src/lib.rs"]) == whole
    assert choose(["compiler/fuzz/Cargo.lock"]) == ([], False, True)
    [row], *rest = choose(["selfhost/main.paco", "docs/guide/syntax.md"])
    assert row["tests"] == "guide:: selfhost::" and row["llvm"] and rest == [False, False]

    sources = {path: path.read_text(encoding="utf-8") for path in ROOT.glob("compiler/*/tests/*.rs")}
    for name in {name for _, tests in RULES for name in tests or []}:
        module, _, test = name.rpartition("::")
        found = [path for path, text in sources.items() if module in ("", path.stem) and f"fn {test}" in text]
        assert found, f"no test is named {name}"


def main():
    if sys.argv[1:] == ["--check"]:
        return check()
    if sys.argv[1:2] == ["--all"]:
        images = sys.argv[2:]
        rows, fmt, deny = [row for row in ROWS if "all" in images or row["os"] in images], True, True
    else:
        rows, fmt, deny = choose(sys.stdin.read().splitlines())
    print("matrix=" + (json.dumps({"include": rows}) if rows else ""))
    print(f"fmt={json.dumps(fmt)}\ndeny={json.dumps(deny)}")


if __name__ == "__main__":
    main()
