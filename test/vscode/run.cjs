// Runs inside a real VS Code. Start it with: npm run test:vscode
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const vscode = require("vscode");
const until = async (what, get) => {
  for (let i = 0; i < 150; i++) { const v = await get(); if (v) return v; await new Promise((r) => setTimeout(r, 200)); }
  throw new Error(`timed out waiting for ${what}`);
};
const steps = async () => {
  const [file] = await vscode.workspace.findFiles("max.ts");
  const doc = await vscode.workspace.openTextDocument(file);
  const editor = await vscode.window.showTextDocument(doc);
  const problems = () => vscode.languages.getDiagnostics(file).filter((d) => d.source === "tsproof");
  const lens = async () => (await vscode.commands.executeCommand("vscode.executeCodeLensProvider", file)).map((l) => l.command?.title).find((t) => /proved|supported/.test(t ?? ""));
  const [d] = await until("a problem", () => problems().length && problems());
  assert.equal(d.range.start.line, 4);
  assert.match(d.message, /^Not proved: r >= a && r >= b\nFails for a = -?\d+, b = -?\d+, result = /);
  assert.match(await lens(), /^✗ not proved \(1 of 2 goals\)$/);
  const at = doc.getText().indexOf("a < b");
  await editor.edit((e) => e.replace(new vscode.Range(doc.positionAt(at), doc.positionAt(at + 5)), "a > b"));
  assert.equal(problems().length, 1); // nothing runs until the file is saved
  await doc.save();
  await until("the problem to clear", () => problems().length === 0);
  assert.equal(await until("proved", async () => ((await lens()) ?? "").startsWith("✓") && lens()), "✓ proved");
};

// The launcher's exit code says nothing about the test, so leave the result in a file.
exports.run = async () => {
  const say = (text) => fs.writeFileSync(path.join(vscode.workspace.workspaceFolders[0].uri.fsPath, "result.txt"), text);
  try { await steps(); say("passed"); } catch (e) { say(e.stack); throw e; }
};
