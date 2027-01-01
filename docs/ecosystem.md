# The Paco ecosystem

What may live in `stdlib`, what an official library is, and the rules that keep
the compiler from depending on either. What `stdlib` admits is decided in
[RFC 0015, standard library scope](https://github.com/pacolang/rfcs/blob/main/text/0015-standard-library-scope.md);
this page is the checklist contributors and CI use.

## Repositories

One organization, `github.com/pacolang`. One repository per project:

- `pacolang/paco` — the core: compiler, runtime and `stdlib`. One version, one
  release, one test suite.
- `pacolang/<name>` — one repository per official library, its own version,
  changelog and maintainers. Repository name defaults to the module name a
  program imports (`github.com/pacolang/string` for `stdlib::string` moved out,
  for example); a repository grouping several closely-related, separately-
  importable modules (so depending on one does not pull in another's link
  requirements) is the exception, not the default.

Nothing else. No `pacolang/.github` shared workflow repository and no
`pacolang/template` repository until a second official library actually exists
to justify factoring shared setup out of the first one's own CI.

## Standard-library admission reasons

A module or type stays in `stdlib` only for a reason checkable from its own
source:

| # | Reason | Checkable from |
|---|--------|-----------------|
| 1 | `#[builtin]` | A literal `#[builtin(...)]` attribute, or the compiler hardcoding recognition of the item's exact name/path in `paco-types` or `paco-mir` |
| 2 | Prelude entry | The item is in the spec §13 prelude table (in scope without import), or the module exists only to make already-prelude names explicitly importable |
| 3 | `paco_rt_*`/`extern` symbol | The module wraps a runtime-intrinsic function name the compiler resolves directly (`paco-resolve`'s builtin name list), or an `extern "C"` block |
| 4 | No compiler feature needs it, but every official library's public signature does | Ordinary Paco code kept in `stdlib` as the common vocabulary official libraries are written in terms of — the one reason that needs a human judgment call, recorded here |

Reasons 1–3 are structural and mechanically checked (`scripts/check_std_scope.py`,
the static-link CI job). Reason 4 is a documented judgment, not re-litigated per
pull request. **No type is admitted because a compiler feature is merely useful
with it** — const-generic shape checking, `Differentiable`, `#[derivative]`,
the float types and the numeric traits all work on any type, and none of
them is a reason to keep a specific type in `stdlib`.

## Every `stdlib` module today

| Module | Path | Reasons | Notes |
|--------|------|---------|-------|
| `core` | `stdlib/core/` | 2 | The prelude itself (spec §13): `Option`/`Result`, the operator and conversion traits, `Vec`/`Map`/`Set`/`StringBuf` (over the compiler-resolved slice builtins `slice_of_zeros`, `slice_take` and `slice_sort_native`), and the comptime-reflection types (`FieldInfo`/`FieldIter`) behind the compiler-resolved `fields_of`/`type_name`/`splice_field`/`code_to_string` builtins. `paco-driver` also loads this one module implicitly, before any `use`. |
| `string` | `stdlib/string.paco` | 3 | `methods string { ... }` wraps the runtime-intrinsic string functions (`string_char_at`, `string_slice_utf8`, `string_to_bytes`, `string_from_bytes`, `string_len_bytes`, `string_byte_at`, `string_next_char_boundary`, `string_parse_float`) that `paco-resolve` resolves by name. Not in the prelude — `use stdlib::string;` is required (spec §13). |
| `io` | `stdlib/io.paco` | 3 | `read_file`/`write_file`/`read_stdin`/`read_line`/`print_err` wrap the runtime intrinsics `fs_read_to_string`/`fs_write_string`/`stdin_read_to_string`/`stdin_read_line`/`stderr_write`, and `write`/`write_bytes`/`flush`/`write_err` wrap `stdout_write_string`/`stdout_write_bytes`/`stdout_flush`/`stderr_write_string`. On Unix, reading stdin from a pipe, socket or terminal suspends the task, not its worker. |
| `fs` | `stdlib/fs.paco` | 3 | Files as bytes, directories, renaming and metadata, over the runtime intrinsics `rt_fs_*`. Every operation returns a `Result` with an `io::IoError`. |
| `process` | `stdlib/process.paco` | 3 | `Command`, `ExitStatus` and `Output` wrap the runtime intrinsics `rt_process_run`, which waits on the blocking pool, and `rt_process_replace`. |
| `time` | `stdlib/time.paco` | 3 | `Duration`/`Instant`/`SystemTime`/`sleep` wrap the runtime intrinsics `rt_sleep_ns`/`rt_monotonic_ns`/`rt_wall_ns`, and `Scope::deadline` wraps `rt_scope_deadline`. |
| `mem` | `stdlib/mem.paco` | 2 | `replace` wraps the compiler-resolved builtin `value_replace`, which `Option::take` in the prelude uses too. |
| `task` | `stdlib/task.paco` | 3 | `cancelled()` wraps the runtime intrinsic `rt_cancelled`, and `with_stack` starts a task with a stack of a chosen size. `scope` and `Scope` are in the prelude (`stdlib/core/scope.paco`). |
| `env` | `stdlib/env.paco` | 3 | `args()` wraps the runtime intrinsics `arg_count`/`arg_at`; `exit(code)` wraps `rt_exit`, which flushes buffered stdout and ends the process with `code`; `var`, `current_dir`, `current_exe`, `os` and `arch` wrap `rt_env_*`. |
| `path` | `stdlib/path.paco` | 3 | Joining paths and taking them apart, over the runtime intrinsics `rt_path_*`, which know the drive and share prefixes of a Windows target. |
| `net` | `stdlib/net.paco` | 3 | `listen`/`listen_on`/`Listener`/`Stream`/`connect`/`connect_timeout` wrap the runtime intrinsics `rt_tcp_listen`, `rt_tcp_port`, `rt_tcp_connect`, `rt_tcp_accept`, `rt_tcp_read`, `rt_tcp_read_string`, `rt_tcp_write`, `rt_tcp_set_deadline`, `rt_tcp_close`, `rt_tcp_stop_listening` and `rt_tls_start`. TLS is here because a library could only offer it by linking OpenSSL, which gives up the static executable: the runtime carries rustls, and a Linux program that never calls `start_tls` links none of it. `connect` takes an IPv4 or IPv6 literal or a DNS name, resolves names on the blocking pool and tries every address in order. Every operation returns a `Result` whose `NetError` carries the OS error's kind and message; none prints anything. |
| `sync` | `stdlib/sync.paco` | 2 | No content of its own: every type it would hold (`Rc`/`Arc`/`Cell`/`RefCell`/`Mutex`/`RwLock`, `channel`/`Sender`/`Receiver`/`spawn_blocking`/`TaskPanic`) is already a compiler-registered prelude type (`paco-types`), not `.paco` source. The module exists so `use stdlib::sync;` resolves for code that wants an explicit, qualified import of prelude-level synchronization primitives. |
| `collections` | `stdlib/collections.paco` | 2 | Same shape as `sync`: `Vec`/`Map`/`Set`/`StringBuf` are prelude entries (defined in `stdlib/core/collections.paco`); this module reserves `stdlib::collections` as their explicit-import path. |
| `dims` | `stdlib/dims.paco` | 1 | `Shaped` and `DimError` are hardcoded by name in `paco-types` (the named-dimension diagnostics, e.g. `PACO-E0345`, name `Shaped` directly); `dim`/`with_dims`/`as_dims`/`assume_dims`/`erase_dims` are the fixed intrinsic set `paco-mir`'s lowering recognizes ([RFC 0020, shape generics](https://github.com/pacolang/rfcs/blob/main/text/0020-shape-generics.md)). Only `witness`'s implementation is ordinary Paco code — the trait and intrinsics it supports are not. |
| `autodiff` | `stdlib/autodiff.paco` | 1 | `grad` carries the literal `#[builtin(grad)]` attribute ([RFC 0021, automatic differentiation](https://github.com/pacolang/rfcs/blob/main/text/0021-automatic-differentiation.md)). |
| `test` | `stdlib/test.paco` | 1 | Every assertion (`assert`, `assert_eq`, `assert_ne`, `assert_true`, `assert_false`, `assert_some`, `assert_none`, `assert_ok`, `assert_err`) carries its own `#[builtin(name)]` attribute; the compiler replaces the call, not the written body. |

`scripts/check_std_scope.py` verifies this table's module set matches the real
`stdlib/` tree (every `.paco` file directly under `stdlib/` by its file stem, plus
`core` for the whole `stdlib/core/` directory) in both directions, and that no
`.paco` file under `stdlib/` contains a `use` of anything other than `stdlib::...`.

The static-link CI job builds a program importing every module in this table with
`--link static`, proving none of them introduces a dynamic-linking requirement
(`extern` blocks make `--link static` a compile error, PACO-E0804).

## Official library admission

Proposed the same way any language change is: a design issue, settled
before a repository is created. A library is official when:

- It satisfies none of the `stdlib` admission reasons above (if it did, it would be
  in `stdlib`, not a library) — it is domain code, not language-core code.
- It depends only on `stdlib` and other official libraries: never on community
  code, and never in a cycle with another official library.
- Its `paco.mod` declares the range of core compiler versions it supports
  ([RFC 0014, packages](https://github.com/pacolang/rfcs/blob/main/text/0014-packages.md)).
- If it uses `extern` or `unsafe`, its README says so and shows the `ffi` line a
  project needs in its `paco.mod` (`PACO-E1010`).
- It has an owner who commits to the compatibility and versioning rules below.

A library is retired by archiving its repository and removing its row from this
page and from `README.md`; nothing about retirement is compiler- or
CI-enforced — a retired library simply stops being listed as official, and
existing imports keep resolving to the tag they were pinned to
([RFC 0014, packages](https://github.com/pacolang/rfcs/blob/main/text/0014-packages.md): decentralized, no registry to remove an entry from).

## Every official library today

| Library | What it does |
|---------|--------------|
| [`tensor`](https://github.com/pacolang/tensor) | `Tensor`, its operations and derivatives |
| [`math`](https://github.com/pacolang/math) | `Matrix` and `DataFrame`, built on `tensor` |
| [`blas`](https://github.com/pacolang/blas) | Optional binding to the system `libblas`, for `tensor` |
| [`toml`](https://github.com/pacolang/toml) | Reads and writes TOML 1.0 |
| [`json`](https://github.com/pacolang/json) | Reads and writes JSON (RFC 8259) |
| [`cli`](https://github.com/pacolang/cli) | Options, arguments, subcommands and help of a command-line program |
| [`http`](https://github.com/pacolang/http) | HTTP/1.1 server and client |

`toml`, `json` and `cli` are the formats and the command line that the compiler
needs once it is written in Paco
([#386](https://github.com/pacolang/paco/issues/386)). They are libraries and
not `stdlib` modules because none of the admission reasons above applies to
them, and because a library can release a breaking version to fix its API while
`stdlib` can't.

## Dependency rules

- The compiler and runtime never depend on or name a library type. This is the
  structural half of reasons 1–3 above and the reason `check_compiler_names.py`
  exists as defense-in-depth on top of it.
- `stdlib` imports only `stdlib`.
- An official library imports only `stdlib` and other official libraries.
- No cycles between official libraries.

## Versioning

- The core (compiler, runtime, `stdlib`) has one version. A release of one is a
  release of all three.
- Each official library follows its own semantic version, independent of the
  core's.
- A version of a library starts as a release candidate. Its first tag is
  `vX.Y.Z-rc.1`, and a fix found while testing it goes into the next one,
  `vX.Y.Z-rc.2`. `vX.Y.Z` is created on the commit of the last candidate, when no
  bug is known in it.
- An official library that depends on another one at a candidate stays a candidate.
- A published tag never moves and is never deleted.
- `paco get` only uses a version that some `paco.mod` names, so a candidate is used
  only by a project that names it or whose dependencies do ([RFC 0014, packages](https://github.com/pacolang/rfcs/blob/main/text/0014-packages.md)).
- Each official library's `paco.mod` states the range of core versions it
  supports; `paco` checks a dependency's declared range against the core's own
  version before compiling.

## Distribution

`scripts/dist.sh` copies `stdlib/` into `lib/paco/stdlib/` alongside the existing
`lib/paco/<target>/` directories. `stdlib_root()` (`paco-driver`) resolves, in
order: `PACO_STD`, then `<exe>/../../lib/paco/stdlib` (via `paco-link`'s
`Toolchain::locate()`), then the development-checkout path
(`CARGO_MANIFEST_DIR/../../stdlib`). Official libraries are never bundled with the
distribution — they are fetched with `paco get` like any other dependency.
