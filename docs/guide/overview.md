# Paco

Paco is a compiled, general-purpose language with ownership instead of a garbage
collector, and tasks instead of `async`. This guide describes the compiler that
printed it. Read this page and the topics your change touches before writing Paco:
much of what you know from Go or Rust is spelled another way here.

```paco
module main;

use stdlib::string;

struct Word {
    text: string,
    count: i64,

    fn show(&self) -> string {
        self.text + ": " + self.count.display()
    }
}

fn count_words(text: &string) -> Vec<Word> {
    let mut counts: Map<string, i64> = Map::new();
    for word in text.split(&" ") {
        let count = counts.get_or_insert(word.clone(), 0);
        *count += 1;
    }
    let mut words = Vec::new();
    for (text, count) in counts {
        words.push(Word { text, count });
    }
    words.sort_by(|a, b| a.text.cmp(&b.text));
    words
}

fn main() {
    let words = count_words(&"to be or not to be");
    for word in &words {
        print(word.show());
    }
}
```

## Different from Rust

- Methods go inside the `struct` or `enum` block. There is no `impl`. A
  `methods T { ... }` block extends a type of another module.
- A type satisfies a trait by having its methods. Only a trait with type
  parameters, or with no required method, needs `methods T: Trait { ... }`.
- The owned text type is `string` and its builder is `StringBuf`. A literal is
  a `string`, and a parameter that only reads text is `&string`. There is no `str`.
- `[a, b, c]` is an array `[T; N]`, stored inline, never a `Vec`. A slice is `[]T` (owned)
  and its view is `&[]T`; `&array` is accepted where a `&[]T` is expected.
- `use` binds a whole module and calls stay qualified: `io::read_file(&path)`.
  No selective or wildcard import.
- Lengths and indices are `i64`. There is no `usize`.
- Generic arguments need no `::` before `<`: `channel<i64>(8)`, `it.collect<Vec<i64>>()`.
- `print(x)` takes one value and ends the line. There are no macros and no
  format strings: join text with `+` and `x.display()`.
- `Mutex` and `RefCell` have no guard: `m.update(|v| *v += 1)`, `m.read(|v| v.len())`.
- Functions are not `async`. Any call can wait, and only its task is suspended.
- `&v` on an `Rc`, `Arc` or `Box` is accepted where a `&T` is expected, and a `&mut T`
  is accepted as the argument for a `&T`.

## Different from Go

- No garbage collector: a value has one owner, and passing it moves it. Borrow with
  `&` or `&mut`, or write `.clone()`.
- No `nil`, no zero values, no `if err != nil`. Use `Option`, `Result` and `?`.
- `match` covers every case.
- Statements end in `;`. The last expression of a block, without `;`, is its value.
- Private by default, exported with `pub`. Capital letters mean nothing.
- `spawn f(x)` returns a handle, and a panic in a task ends that task only.
- No mutable global state.

## After an edit

```
paco check --json main.paco   types and borrows, as one JSON object per line
paco fix                      make the fixes marked `mechanical`: imports, `&`, `;`
paco explain PACO-E0504       what a diagnostic means, its cause and its fix
paco fmt --write main.paco    the only formatting there is
paco test                     the #[test] functions of every _test.paco file
```

A fix marked `review` is a decision, and `placeholder` leaves a `todo()`: read those
and make them yourself.

For `paco explain`, diagnostic codes are case-insensitive and the `PACO-` prefix
is optional.

To find something out, ask the compiler. A symbol is a path, such as `Vec::push`,
`stdlib::string::trim` or `geo/shape::area`, or a `<file>:<line>:<column>`:

```
paco query sig Vec::push         parameters, and whether each is moved or borrowed
paco query doc <symbol>          declaration and documentation
paco query refs <symbol>         every use in the project
paco query type main.paco:6:9    the type of an expression
paco query outline main.paco     what a file declares
paco query todos                 each `todo()`, with the type that belongs there
paco rename <symbol> <name>      the edits of a rename; --write makes them
```

Then `paco run` to run the program, and `paco build --release` for the binary
you ship. `paco check` takes a file, and in a project reads its whole module.

The warnings are lints with a name, such as `unhandled_result`. With
`--deny-warnings` these commands fail on one. When the code is right as it is, put
`#[allow(unhandled_result)]` on the function.

`paco new <name>` creates a project, a directory with a `paco.mod`.

## Topics

Print one with `paco guide <topic>`.

```
