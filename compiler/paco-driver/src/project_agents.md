# Working on this project

This project is written in Paco. Before you write or change any Paco, run
`paco guide`, and then `paco guide <topic>` for the topics your change touches.
It describes the installed compiler. Don't rely on what you know from Go or Rust.

After every edit:

```
paco check --json main.paco
paco fix
paco test
paco fmt --write <file>
```

Ask the compiler instead of searching the text: `paco query sig Vec::push` has a
function's parameters, `paco query doc` its documentation, `paco query refs` every use,
and `paco query outline <file>` what a file declares. `paco rename <symbol> <name> --write`
renames in the whole project.

`paco fix` makes only the fixes that can't be wrong. The others are in what `paco check`
prints: read them first.

`paco explain <code>` tells what a diagnostic means, its cause and its fix.

`paco run` runs the program, and `paco build --release` builds the one to ship.
