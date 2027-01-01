# Standard library

These are in scope everywhere, without an import:

| Kind | Names |
|---|---|
| Functions | `print` `panic` `todo` `drop` `channel` `spawn_blocking` |
| Results | `Option` `Some` `None` `Result` `Ok` `Err` |
| Collections | `Vec` `Map` `Set` `StringBuf` |
| Ownership | `Box` `Rc` `Arc` `Cell` `RefCell` `Mutex` `RwLock` |
| Tasks | `Sender` `Receiver` `TaskPanic` |
| Traits | see `traits` |

Everything else is in a module that the file imports.

## Collections

There is no literal for a `Vec` or a `Map`. Build one with `new`, or `collect` it:
`[1, 2, 3].into_iter().collect<Vec<i64>>()`.

```paco
module main;

fn main() {
    let mut names = Vec::new();
    names.push("Bia");
    names.push("Ana");
    names.sort();
    print(names[0]);
    print(names.join(&", "));

    let mut ages = Map::new();
    ages.insert("Ana", 31);
    *ages.get_or_insert("Bia", 0) += 1;
    match ages.get(&"Ana") {
        Some(age) => print(*age),
        None => print("unknown"),
    }
    let mut seen: Set<i64> = Set::new();
    seen.insert(3);
    print(seen.contains(&3));
}
```

| Type | Methods |
|---|---|
| `Vec<T>` | `push(v)` `pop()` `insert(i, v)` `remove(i)` `set(i, v)` `len()` `is_empty()` `first()` `last()` `get(i)` and their `_mut` forms, `clear()` `truncate(n)` `extend(vec)` `retain(keep)` `reverse()` `swap(i, j)` `sort()` `sort_by(compare)` `sort_by_key(key)` `contains(&v)` `iter()` `clone()` |
| `Vec<string>` | `join(&separator)` |
| `Map<K, V>` | `insert(k, v)` `get(&k)` `get_or_insert(k, v)` `remove(&k)` `contains_key(&k)` `len()` `is_empty()` `clear()` `iter()` `clone()` |
| `Set<T>` | `insert(v)` `remove(&v)` `contains(&v)` `len()` `is_empty()` `clear()` `iter()` `clone()` |

- `get`, `first` and `last` return a borrow, `Option<&T>`. `v[i]` panics out of
  bounds. Lookups borrow the key.
- The compare function of `sort_by` returns a negative number, 0 or a positive one.
- A `Map` and a `Set` have no order. Sort the keys when it matters.
- A key needs `Eq` and `Hash`: the integers, `bool`, `char`, `string`, tuples of them,
  and a type with `#[derive(Eq, Hash)]`.
- `&buf[a..b]` views part of a `[]T`.

## Text

`use stdlib::string;` adds the methods of `string`.

```paco
module main;

use stdlib::string;

fn main() {
    let line = "  name = Ana  ";
    let parts = line.trim().split(&"=").collect<Vec<&string>>();
    print(parts[0].trim() + "/" + parts[1].trim());
    print("42".parse_int().unwrap_or(0) + 1);

    let mut text = StringBuf::new();
    for c in "abc".chars() {
        text.push(c);
        text.push_str("-");
    }
    print(text.to_string());
}
```

- `len()` counts bytes, and `is_empty()` is whether there are none. `chars()` walks characters and `bytes()` bytes.
- `split(&sep)` and `lines()` iterate over the parts: use `for`, or
  `.collect<Vec<&string>>()` to index them. `trim`, `trim_start` and `trim_end`
  remove spaces. All of them give a `&string`, a view of the text that copies
  nothing. Call `.clone()` on it to keep it as a `string`. `contains`, `starts_with` and `ends_with` test.
  `find(&text)` gives the byte where it starts.
- `strip_prefix(&prefix)` is an `Option` with a view of what follows the prefix.
  `replace(&from, &to)` and `repeat(count)` make a new `string`.
- `parse_int`, `parse_uint` and `parse_float` return an `Option`. With `_radix(16)`,
  the integer ones read another base.
- `get(start..end)` is a view of a part, by bytes, and is `None` when it cuts a
  character. A string can't be indexed. `as_bytes()` is a `&[]u8` of the text, and
  `to_bytes()` a copy to change.
- `to_lower` and `to_upper` change ASCII letters.
- A `char` has `is_ascii_digit`, `is_ascii_alphabetic`, `is_ascii_alphanumeric`,
  `is_ascii_lowercase`, `is_ascii_uppercase`, `is_ascii_whitespace`, `to_digit(radix)`
  and `len_utf8`.
- Build a long text in a `StringBuf`, which has `len()` and `is_empty()` too. `a + b` in a
  loop copies it each time.

## Files, programs and the environment

| Module | Has |
|---|---|
| `io` | `read_file(&path)` `write_file(&path, &text)` `read_line()` `read_stdin()` `write(&text)` `write_err(&text)` `flush()`, and `IoError` with its `ErrorKind` |
| `fs` | bytes and directories: `read` `write` `list` `create_dir` `remove_file` `remove_dir_all` `rename` `metadata` `exists` `canonical` |
| `path` | `join(&a, &b)` `parent` `file_name` `stem` `extension` `is_absolute` |
| `env` | `args()` `var(&name)` `current_dir()` `exit(code)` `os()` `arch()` |
| `process` | `Command::new(program)`, then `arg(a)` `env(name, value)` `dir(path)` `stdin(text)`, and `status()` or `output()` |
| `net` | `listen(port)`, `listen_on(&address, port)`, `connect(&host, port)` and `connect_timeout`, all TCP; `stream.set_deadline(limit)`, `close()` on a listener or a stream, `stream.start_tls(&host)` |
| `time` | `Duration::seconds(n)` and `millis(n)`, `sleep(d)`, `Instant::now()`, `SystemTime::now()` |
| `mem` | `replace(&mut place, value)`, which returns the old value |
| `test` | assertions, see `testing` |
| `autodiff` | `grad(f, inputs)`, see `tensors` |
| `dims` | named dimensions, see `tensors` |

```paco
module main;

use stdlib::env;
use stdlib::io;
use stdlib::path;
use stdlib::process;

fn save(dir: &string, text: &string) -> Result<(), io::IoError> {
    let file = path::join(dir, &"notes.txt");
    io::write_file(&file, text)?;
    let mut list = process::Command::new("ls");
    list.arg("-l");
    list.dir(dir.clone());
    let output = list.output()?;
    if !output.status.success() {
        io::write_err(&"ls failed\n")?;
    }
    Ok(())
}

fn main() {
    let args = env::args();
    if args.len() < 2 {
        print("usage: save <dir>");
        env::exit(2);
    }
    match save(&args[1], &"hello\n") {
        Ok(_) => print("saved"),
        Err(error) => print(error.display()),
    }
}
```

- Functions that can fail return a `Result` with an `io::IoError`. `error.display()`
  names the path and the reason, and `error.kind` can be matched.
- `args()[0]` is the program itself.
- Join paths with `path::join`, not with `+`.
- `Command` runs no shell. Each `arg` arrives as written.

`net::NetError` has `display()` and `kind` as well.

HTTP, TOML, JSON, command-line parsing, tensors and linear algebra are not in the
standard library. They are official libraries, each in its own repository (see
`modules`).
