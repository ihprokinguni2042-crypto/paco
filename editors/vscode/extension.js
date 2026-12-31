// Starts `paco lsp` and connects the editor to it. Everything the extension
// knows about Paco, apart from the colours, comes from there.
const { commands, window, workspace, env, Uri } = require("vscode");
const { LanguageClient, State } = require("vscode-languageclient/node");

const INSTALL = "https://github.com/pacolang/paco#readme";

let client;

async function start() {
  const command = workspace.getConfiguration("paco").get("path") || "paco";
  client = new LanguageClient(
    "paco",
    "Paco",
    { command, args: ["lsp"] },
    {
      documentSelector: [{ scheme: "file", language: "paco" }],
      synchronize: { fileEvents: workspace.createFileSystemWatcher("**/{*.paco,paco.mod}") },
    },
  );
  try {
    await client.start();
  } catch (error) {
    client = undefined;
    const install = "How to install";
    const settings = "Open settings";
    const picked = await window.showErrorMessage(
      `Paco: \`${command} lsp\` did not start (${error.message}). It needs paco 0.1.0-rc.2 or later.`,
      install,
      settings,
    );
    if (picked === install) await env.openExternal(Uri.parse(INSTALL));
    if (picked === settings) await commands.executeCommand("workbench.action.openSettings", "paco.path");
  }
}

async function stop() {
  const running = client;
  client = undefined;
  if (running && running.state !== State.Stopped) await running.stop();
}

async function restart() {
  await stop();
  await start();
}

function activate(context) {
  context.subscriptions.push(
    commands.registerCommand("paco.restartServer", () => (workspace.isTrusted ? restart() : undefined)),
    workspace.onDidChangeConfiguration((change) => {
      if (workspace.isTrusted && change.affectsConfiguration("paco.path")) return restart();
    }),
    workspace.onDidGrantWorkspaceTrust(start),
  );
  // Not awaited: the message about a missing `paco` waits for the person.
  if (workspace.isTrusted) start();
}

module.exports = { activate, deactivate: stop };
