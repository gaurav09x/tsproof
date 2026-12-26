const vscode = require("vscode");
const { spawn } = require("node:child_process");
const fs = require("node:fs");
const path = require("node:path");
const { fromReport } = require("./results.js");

/** The tsproof installed closest to the file. */
const findCli = (file) => {
  for (let dir = path.dirname(file); ; dir = path.dirname(dir)) {
    const cli = path.join(dir, "node_modules", "tsproof", "dist", "cli.js");
    if (fs.existsSync(cli)) return cli;
    if (dir === path.dirname(dir)) return undefined;
  }
};

const activate = (context) => {
  const diagnostics = vscode.languages.createDiagnosticCollection("tsproof");
  const output = vscode.window.createOutputChannel("tsproof");
  const status = vscode.window.createStatusBarItem(vscode.StatusBarAlignment.Left);
  const lensesChanged = new vscode.EventEmitter();
  /** What is shown in each file, and which check it came from: checking a file also checks what it imports. */
  const shown = new Map();
  const waiting = new Map();
  let running;

  const isOpen = (file) => vscode.workspace.textDocuments.find((d) => d.uri.fsPath === file);
  const clear = (from, keepOpen = false) => {
    for (const [f, s] of shown) if (s.from === from && !(keepOpen && f !== from && isOpen(f))) { shown.delete(f); diagnostics.delete(vscode.Uri.file(f)); }
    lensesChanged.fire();
  };

  const show = (from, report) => {
    const { problems, lenses } = fromReport(report);
    clear(from);
    const levels = { error: vscode.DiagnosticSeverity.Error, warning: vscode.DiagnosticSeverity.Warning, information: vscode.DiagnosticSeverity.Information };
    for (const name of new Set([...report.files, ...problems.keys()])) {
      const uri = vscode.Uri.file(name), doc = isOpen(uri.fsPath);
      shown.set(uri.fsPath, { from, lenses: lenses.get(name) ?? [] });
      diagnostics.set(uri, (problems.get(name) ?? []).map((p) => {
        const start = new vscode.Position(p.line, p.column);
        const end = doc?.getWordRangeAtPosition(start, /[^;]+/)?.end ?? start.translate(0, 1);
        const d = new vscode.Diagnostic(new vscode.Range(start, end), p.message, levels[p.severity]);
        d.source = "tsproof";
        d.code = p.code;
        return d;
      }));
    }
    lensesChanged.fire();
    for (const e of report.errors) if (!e.file) output.appendLine(`${from}: ${e.message}`);
  };

  /** Runs one check at a time, in its own process, so typing is never held up. */
  const next = () => {
    if (running) return;
    const [file, job] = waiting.entries().next().value ?? [];
    if (!file) { status.hide(); return; }
    waiting.delete(file);
    status.text = "$(sync~spin) tsproof";
    status.show();
    const node = vscode.workspace.getConfiguration("tsproof").get("nodePath", "node");
    const child = spawn(node, [job.cli, "check", file, "--json"], { cwd: path.dirname(file) });
    const mine = { file, child, stopped: false };
    running = mine;
    let out = "", err = "";
    child.stdout.on("data", (d) => { out += d; });
    child.stderr.on("data", (d) => { err += d; });
    const finish = (problem) => {
      if (running !== mine) return;
      running = undefined;
      if (!mine.stopped) {
        let report;
        if (!problem) try { report = JSON.parse(out); } catch { problem = err || "tsproof did not return a report"; }
        if (report) show(file, report);
        else {
          output.appendLine(`${file}: ${problem}`);
          if (job.asked) output.show(true);
        }
      }
      next();
    };
    child.on("error", (e) => finish(`could not start ${node}: ${e.message}`));
    child.on("close", () => finish());
  };
  const stop = (file) => {
    waiting.delete(file);
    if (running?.file === file) { running.stopped = true; running.child.kill(); }
  };

  const check = (doc, asked = false) => {
    const file = doc.uri.fsPath;
    if (doc.uri.scheme !== "file" || !/\.[mc]?tsx?$/.test(file) || /\.d\.[mc]?ts$/.test(file) || file.includes(`${path.sep}node_modules${path.sep}`)) return;
    stop(file);
    // A file that never mentions tsproof has no contracts.
    if (!doc.getText().includes("tsproof")) { clear(file); return; }
    const cli = findCli(file);
    if (cli) { waiting.set(file, { cli, asked }); next(); }
    else if (asked) vscode.window.showWarningMessage("tsproof is not installed in this project. Run: npm install --save-dev tsproof");
  };

  context.subscriptions.push(
    diagnostics, output, status, lensesChanged,
    vscode.languages.registerCodeLensProvider([{ language: "typescript", scheme: "file" }, { language: "typescriptreact", scheme: "file" }], {
      onDidChangeCodeLenses: lensesChanged.event,
      provideCodeLenses: (doc) => (shown.get(doc.uri.fsPath)?.lenses ?? []).map((l) => new vscode.CodeLens(new vscode.Range(l.line, 0, l.line, 0), { title: l.title, command: "tsproof.check" })),
    }),
    vscode.commands.registerCommand("tsproof.check", () => { const d = vscode.window.activeTextEditor?.document; if (d) check(d, true); }),
    vscode.workspace.onDidSaveTextDocument((d) => { if (vscode.workspace.getConfiguration("tsproof").get("checkOnSave", true)) check(d); }),
    vscode.workspace.onDidOpenTextDocument((d) => check(d)),
    vscode.workspace.onDidCloseTextDocument((d) => { stop(d.uri.fsPath); clear(d.uri.fsPath, true); }),
    { dispose: () => { waiting.clear(); if (running) { running.stopped = true; running.child.kill(); } } },
  );
  vscode.workspace.textDocuments.forEach((d) => check(d));
};

module.exports = { activate, deactivate: () => {} };
