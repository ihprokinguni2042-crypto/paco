# Syntax

A file is a `module` line, then `use` lines, then items, in that order. A lone
script may leave out the `module` line. A byte order mark at the start of a file is
skipped, and `paco fmt` removes it.

```paco
module main;

use stdlib::string;

const LIMIT: i64 = 3;

fn add(a: i64, b: i64) -> i64 {
    a + b
}

fn describe(n: i64) -> string {
    if n < 0 {
        return "negative";
    }
    let size = if n > LIMIT { "large" } else { "small" };
    size + " number"
}

fn main() {
    let total = add(1, 2);
    let mut left = total;
    while left > 0 {
        left -= 1;
    }
    for i in 0..LIMIT {
        print(i);
    }
    print(describe(total));
}
```

- `let` binds an immutable name and `let mut` a mutable one, and always gives it a
  value: `let x;` is an error. Mutability belongs to
  the binding: a struct is entirely mutable or entirely immutable.
- Statements end in `;`. The last expression of a block, without `;`, is its value.
  `if`, `match` and `{ }` are expressions, and need no `;` as statements.
- `while`, `loop`, `for x in xs`, `break` and `continue`. `break value` ends
  a `loop` and gives it that value: `let n = loop { break 5; };`. `a..b` leaves `b`
  out and `a..=b` includes it.
- `// comment`, `/* comment */`, and `/// doc` above an item, a field or a method.
- An argument can carry the name of its parameter, `channel<i64>(capacity: 8)`, and
  stays in its place. There are no default values and no overloading.
- Operands and arguments are evaluated from left to right.
- A constant needs its type and a value known at compile time. There are no global
  variables: pass state, or share it in an `Arc`.

## Types

| Kind | Types |
|---|---|
| Integers | `i8` `i16` `i32` `i64` `u8` `u16` `u32` `u64` |
| Floats | `f64` `f32` `f16` `bf16`; `f8e4m3` and `f8e5m2` only store |
| Others | `bool` `char` `string` `()` |
| Tuples | `(i64, string)`, read with `let (a, b) = t`. There is no `t.0` |
| Arrays | `[T; N]` holds `N` elements inline: `[1, 2, 3]`, `[0.0; 16]`, `[[f32; 4]; 4]` |
| Slices | `[]T` owns a fixed number of elements, `slice_of_zeros<i64>(3)`; `&[]T` and `&mut []T` view them |
| Functions | `fn(A) -> R` and `move fn(A) -> R`, see `closures` |

- An array's length is part of its type: a literal, a `const` of the module, a const
  parameter (`fn first<const N: i64>(a: &[i64; N])`), or arithmetic over them. `[value; N]`
  needs a `Copy` value. A constant index outside the array doesn't compile.
- A function that only reads or changes elements takes `&[]T` or `&mut []T`: `sum(&a)`
  works for an array too. A list that grows is a `Vec`, see `stdlib`.
- There is no `int`, `uint`, `byte` or `usize`. Lengths, indices and counts are `i64`.
- A literal takes the type its context expects, and is `i64` or `f64` without one. A
  literal that doesn't fit is an error.
- No number converts by itself. Write `x as f64`. `as` never panics: it truncates or
  extends an integer, and a float that doesn't fit becomes the nearest value. Only a `u8` converts to a `char`; `char::from_u32(code)` gives an `Option<char>`.
- An overflow panics in a debug build and wraps with `--release`. Say what you mean
  with `wrapping_add`, `saturating_add`, `checked_add` or `overflowing_add`, which
  exist for `sub`, `mul`, `div` and `rem` too.
- Integer `/` rounds toward zero. Division by zero and an index out of bounds panic.
- Integers have `min`, `max`, `clamp(low, high)` and `pow(n)`, and the signed ones
  `abs`, `signum` and `rem_euclid(n)`, a remainder that is never negative. `f64` and `f32` have
  `min`, `max`, `clamp`, `abs`, `sqrt`, `powf`, `floor`, `ceil`, `round`, `trunc` and
  `is_nan`.
- `price.to_fixed(2)` is the text of a float with two decimals: `"1.50"`.
- `&&` `||` `!` are logic. `&` `|` `^` `<<` `>>` work on the bits of integers.

```paco
module main;

fn main() {
    let small: u8 = 200;
    print(small.wrapping_add(100));
    print(small as i64 + 100);
    let ratio = 7 as f64 / 2.0;
    print(ratio.sqrt());
    print(ratio.to_fixed(2));
    print((-7).rem_euclid(5).max(1));
    let point = (3, "three");
    let (n, _) = point;
    print(n);
}
```

## Structs and enums

Methods go inside the block, after the fields. `&self` reads, `&mut self` changes
and `self` consumes. A function without `self` is called on the type: `Stack::new()`.

```paco
module main;

struct Stack {
    items: Vec<i64>,

    fn new() -> Stack {
        Stack { items: Vec::new() }
    }

    fn push(&mut self, item: i64) {
        self.items.push(item);
    }

    fn len(&self) -> i64 {
        self.items.len()
    }
}

#[derive(Display, Clone, Eq)]
enum Shape {
    Circle(f64),
    Rectangle { width: f64, height: f64 },
    Empty,
}

fn area(shape: &Shape) -> f64 {
    match shape {
        Shape::Circle(radius) => 3.14 * *radius * *radius,
        Shape::Rectangle { width, height } => *width * *height,
        Shape::Empty => 0.0,
    }
}

fn main() {
    let mut stack = Stack::new();
    stack.push(4);
    print(stack.len());
    let width = 2.0;
    let shape = Shape::Rectangle { width, height: 3.0 };
    print(area(&shape));
    print(shape);
}
```

- A struct literal names every field. `width` alone means `width: width`.
- `methods T { ... }` adds methods to a type of another module.
- `#[derive(..)]` writes `Display`, `Clone`, `Copy`, `Eq`, `Ord`, `Hash` and `Default`.
  There is no `Debug`: `Display` shows the type and its fields.

## Patterns

`match` covers every case, or it is an error.

```paco,error=E0401
module main;

fn name(found: Option<string>) -> string {
    match found {
        Some(text) => text,
    }
}

fn main() {
    print(name(None));
}
```

```paco
module main;

fn kind(n: i64) -> string {
    match n {
        0 => "zero",
        1..=9 => "digit",
        other if other < 0 => "negative",
        _ => "large",
    }
}

fn main() {
    print(kind(7));
    let found = Some(3);
    if let Some(n) = found {
        print(n);
    }
}
```

- A pattern is a literal, a range `1..=9`, a name, `_`, a tuple, a struct, a variant,
  or `name @ pattern`. `..` leaves out the other named fields. `if` after a pattern
  adds a condition.
- `if let` and `while let` test one pattern. `let`, `for` and closure parameters take
  only patterns that always match.
- A `match` on a borrow uses the patterns of the value, and each name is then a
  borrow of its part: read a number with `*n`.

## Text

A `string` is immutable UTF-8, and comparing two compares their text. `a + b` makes a
new one and moves neither. The escapes are `\n` `\t` `\r` `\0` `\\` `\"` `\u{e9}`, and
`\'` in a `char`. `print` shows any value that satisfies `Display`, on a line of its
own, and `x.display()` gives the same text as a `string`. See `stdlib`.
