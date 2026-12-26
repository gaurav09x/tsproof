// Writes std/README.md from the source, so the docs state exactly what is proved.
import fs from "node:fs";
import path from "node:path";
import ts from "typescript";
import { type Fn, loadProject } from "../dist/frontend.js";

const root = path.join(import.meta.dirname, "..");
const TITLES: Record<string, string> = { int: "Integers", array: "Arrays", sorted: "Sorted arrays" };

const clause = (e: ts.Node): string => e.getText().replace(/!(?=[\s)\].,;]|$)/g, "").replace(/\s+/g, " ");

const describe = (fn: Fn): string => {
  const statement = fn.node.parent.parent.parent;
  const about = ts.getJSDocCommentsAndTags(statement).map((d) => ts.getTextOfJSDocComment(d.comment)).join(" ");
  const params = fn.node.parameters.map((p) => p.getText()).join(", ");
  const lines = [`### \`${fn.name}(${params}): ${fn.node.type!.getText()}\``, "", about];
  if (fn.requires.length) lines.push("", "Requires:", ...fn.requires.map((r) => `- \`${clause(r)}\``));
  if (fn.ensures.length) lines.push("", `Proved about the result \`r\`:`, ...fn.ensures.map((e) => `- \`${clause(e.body)}\``));
  if (fn.spec) lines.push("", `Defined as \`${clause((fn.body[0] as ts.ReturnStatement).expression!)}\`.`);
  return lines.join("\n");
};

export const render = (): string => {
  const fns = [...loadProject([path.join(root, "std")]).fns.values()];
  const group = (f: Fn): string => path.basename(f.file.fileName, ".ts");
  const out = [
    "# tsproof/std",
    "",
    "Utilities whose contracts are proved for every allowed input. This page is generated from the source by `npm run docs`.",
    "",
    "Every function also always terminates, never throws, and never overflows a safe integer, as long as its `Requires` conditions hold. Those conditions are not checked at run time.",
    "",
    "`forall(lo, hi, (i) => p)` means `p` holds for every `i` from `lo` up to but not including `hi`. `exists` means it holds for at least one, and `implies(p, q)` means `q` holds whenever `p` does.",
  ];
  for (const [file, title] of Object.entries(TITLES)) {
    out.push("", `## ${title}`, "", `\`import { … } from "tsproof/std/${file}"\``);
    for (const fn of fns) if (group(fn) === file && !fn.spec) out.push("", describe(fn));
  }
  out.push("", "## For contracts only", "", "These define what totals and counts mean. Calling them in running code throws an error.");
  for (const fn of fns) if (fn.spec) out.push("", describe(fn));
  return `${out.join("\n")}\n`;
};

if (import.meta.main) fs.writeFileSync(path.join(root, "std/README.md"), render());
