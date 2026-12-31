// Checks the colours of a sample, and that no line of the standard library or
// the conformance programs leaves the grammar in a string or an attribute.
const assert = require("node:assert");
const fs = require("node:fs");
const path = require("node:path");
const oniguruma = require("vscode-oniguruma");
const { INITIAL, Registry, parseRawGrammar } = require("vscode-textmate");

const root = path.join(__dirname, "../../..");
const file = path.join(__dirname, "../syntaxes/paco.tmLanguage.json");

const SAMPLE = [
  ["module geo;", { module: "keyword", geo: "entity.name.namespace" }],
  ["use github.com/pacolang/json as j;", { "github.com": "entity.name.namespace", as: "keyword", j: "entity.name.namespace" }],
  ["/// The `area`.", { "/// The `area`.": "comment.line.documentation" }],
  ["#[derive(Clone)]", { derive: "entity.other.attribute-name", Clone: "entity.other.attribute-name" }],
  ["pub struct Rect<'a, T> {", { pub: "storage.modifier", Rect: "entity.name.type", "'a": "storage.modifier.lifetime" }],
  ["    fn iter(&mut self) -> i64 {", { fn: "keyword", iter: "entity.name.function", self: "variable.language", i64: "support.type" }],
  ["iter fn count(n: i64) {", { iter: "keyword", count: "entity.name.function" }],
  ["    let c = 'a'; yield 1_000;", { let: "storage.modifier", "'a'": "string.quoted.single", yield: "keyword.control", "1_000": "constant.numeric.integer" }],
  ["    shape::area(0xFF, 2.5e-3) + MAX_SIZE", { shape: "entity.name.namespace", area: "entity.name.function.call", "0xFF": "constant.numeric.hex", "2.5e-3": "constant.numeric.float", MAX_SIZE: "constant.other" }],
  ['    print("a // b\\n"); // c', { "a // b": "string.quoted.double", "\\n": "constant.character.escape", "// c": "comment.line" }],
  ["    for i in 0..10 { b.iter(f) }", { for: "keyword.control", 0: "constant.numeric.integer", 10: "constant.numeric.integer", iter: "entity.name.function.call" }],
];

function pacoFiles(dir) {
  return fs.readdirSync(dir, { withFileTypes: true }).flatMap((entry) => {
    const found = path.join(dir, entry.name);
    if (entry.isDirectory()) return pacoFiles(found);
    return entry.name.endsWith(".paco") ? [found] : [];
  });
}

async function main() {
  const wasm = fs.readFileSync(require.resolve("vscode-oniguruma/release/onig.wasm"));
  await oniguruma.loadWASM(wasm);
  const registry = new Registry({
    onigLib: Promise.resolve({
      createOnigScanner: (patterns) => new oniguruma.OnigScanner(patterns),
      createOnigString: (text) => new oniguruma.OnigString(text),
    }),
    loadGrammar: async () => parseRawGrammar(fs.readFileSync(file, "utf8"), file),
  });
  const grammar = await registry.loadGrammar("source.paco");

  for (const [line, expected] of SAMPLE) {
    const { tokens } = grammar.tokenizeLine(line, INITIAL);
    for (const [text, scope] of Object.entries(expected)) {
      const found = tokens.find((token) => line.slice(token.startIndex, token.endIndex).trim() === text);
      const scopes = found ? found.scopes.join(" ") : tokens.map((token) => line.slice(token.startIndex, token.endIndex));
      assert(found && scopes.includes(scope), `\`${text}\` in \`${line}\` should be ${scope}, not ${scopes}`);
    }
  }

  const files = [...pacoFiles(path.join(root, "stdlib")), ...pacoFiles(path.join(root, "tests/conformance/programs"))];
  assert(files.length > 20);
  for (const name of files) {
    let state = INITIAL;
    for (const line of fs.readFileSync(name, "utf8").split("\n")) state = grammar.tokenizeLine(line, state).ruleStack;
    assert.equal(state.depth, 1, `${name} ends inside another construct`);
  }
  console.log(`grammar: ${SAMPLE.length} lines checked, ${files.length} files read`);
}

main().catch((error) => {
  console.error(error.message);
  process.exit(1);
});
