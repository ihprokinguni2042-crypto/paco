# Paco for Visual Studio Code

[Paco](https://github.com/pacolang/paco) is a compiled language with ownership and
borrowing checked at compile time. This extension colours `.paco` files, also inside
Markdown, and connects the editor to the compiler's language server, `paco lsp`:

- errors and warnings while you type, with their fixes, and the certain ones preferred;
- completion of members, paths, names, `match` arms and struct fields, which also adds
  the `use` of a module;
- types, signatures and documentation on hover;
- go to definition and find all references;
- rename across the project, refused when it would change what the program means;
- the outline of a file and formatting, which also runs when you save.

## Setup

[Install Paco](https://github.com/pacolang/paco#readme), 0.1.0-rc.2 or later. The
extension runs the `paco` in your `PATH`; the setting `paco.path` names another one.

`Paco: Restart Language Server`, in the command palette, starts it again after you
install another version. `paco.trace.server` logs what the editor and the server say.

To turn off formatting on save:

```json
"[paco]": { "editor.formatOnSave": false }
```

## Development

`npm install`, then open this directory in VS Code and press F5. `npm test` checks the
grammar and `npm run package` builds the `.vsix`.
