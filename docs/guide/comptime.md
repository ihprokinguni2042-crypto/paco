# Compile-time code

A `comptime fn` runs while the program is compiled. It is ordinary Paco, without I/O,
tasks or C calls, and with a limit on how long it runs. There are no macros.

It has two uses. The first is a value that is computed once:

```paco
module main;

comptime fn squares_up_to(n: i64) -> i64 {
    let mut sum = 0;
    for i in 1..=n {
        sum += i * i;
    }
    sum
}

const TOTAL: i64 = comptime {
    squares_up_to(10)
};

fn main() {
    print(TOTAL);
}
```

Call it inside `comptime { ... }`, which is an expression. An overflow or a panic there
is a compile error.

A literal in the block takes the type that the context expects of it, as in any other
block: in `const MASK: u8 = comptime { 15 * 16 };`, the numbers are `u8`.

## Generating code

The second is a function that reads a type and returns code. A trait names its function
with `#[derivable(..)]`, and `#[derive(Fields)]` calls it and adds the block it returns:

```paco
module main;

#[derivable(derive_fields)]
trait Fields {
    fn fields(&self) -> string;
}

comptime fn derive_fields(t: type) -> Code {
    let mut names = quote { "" };
    for field in fields_of(t) {
        names = quote { #(names) + #(&field.name) + " " };
    }
    quote {
        methods #(t) {
            pub fn fields(&self) -> string {
                #(names)
            }
        }
    }
}

#[derive(Fields)]
struct User {
    name: string,
    age: i64,
}

fn main() {
    let user = User { name: "Ana", age: 31 };
    print(user.fields());
}
```

| Function | Gives |
|---|---|
| `type_name(t)` | the name of the type |
| `fields_of(t)` | the fields of a struct, each with `name` and `ty` |
| `is_enum(t)` | whether the type is an enum |
| `variants_of(t)` | the variants, each with `name`, `fields` and `named` |

`quote { ... }` is a piece of code, and `#(value)` puts a value into it:

- In an expression, a `Code`, or a string, number, `bool` or `char` as a literal.
- After `methods` or `->`, and before `{` or `::`, a type.
- After `fn`, `.` or `::`, a string that becomes a name.
- Among arguments, the fields of a literal or the arms of a `match`, a `Vec<Code>`
  that is expanded in place.

A `quote` holds a `methods` block, an expression, a `match` arm or a field of a struct
literal. `Code::ident(name)` is an expression that names a variable, and
`Code::join(pieces, separator)` joins expressions. The generated code is type-checked
like the rest, and errors in it are reported at the `#[derive(..)]`.

A derive runs before what the module's derives write exists, so its function, and what
it calls, can only call methods written by hand. Any other compile-time code can call
the derived ones: `comptime { a == b }` works on a type with `#[derive(Eq)]`.

For an enum, build one arm for each variant:

```paco
module main;

#[derivable(derive_label)]
trait Label {
    fn label(&self) -> string;
}

comptime fn derive_label(t: type) -> Code {
    let mut arms: Vec<Code> = Vec::new();
    for variant in variants_of(t) {
        let pattern = quote { #(t)::#(&variant.name) };
        arms.push(quote { #(pattern) => #(&variant.name) });
    }
    quote {
        methods #(t) {
            pub fn label(&self) -> string {
                match self { #(&arms) }
            }
        }
    }
}

#[derive(Label)]
enum Level {
    Low,
    High,
}

fn main() {
    print(Level::High.label());
}
```

## Built in

`#[derive(Display, Clone, Copy, Eq, Ord, Hash, Default)]` needs no code of yours. Each
field must satisfy the trait, or the derive is `PACO-E0354` at that field. `Default` is
for structs only.
