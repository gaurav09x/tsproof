#!/usr/bin/env node
import path from "node:path";
import { parseArgs, styleText } from "node:util";
import { type FunctionReport, type Report, verify } from "./api.ts";
import { type AuditReport, audit } from "./audit.ts";
import { emit } from "./build.ts";
import { type DiffReport, diff } from "./diff.ts";

const HELP = `tsproof: prove that TypeScript functions meet their contracts

  tsproof check <files or folders>            verify, exit 0 only if everything is proved
  tsproof build <files or folders> --out DIR  verify, then write JavaScript with contracts erased

  tsproof audit <files or folders>            find contracts too weak to notice a changed body
  tsproof diff <files or folders> --base REF  fail if a contract got weaker than at git REF

  --guard         with build: exported functions check argument types and requires at run time
  --json          machine-readable report
  --verbose       list proved goals too
  --timeout MS    solver limit per goal (default 10000)
  --dump-smt DIR  save each goal as an SMT-LIB file

Exit codes: 0 proved, 1 not proved, 2 could not run (type errors, bad usage, no contracts)
`;
const color = (c: Parameters<typeof styleText>[0], s: string): string => styleText(c, s, { stream: process.stdout });
const at = (l: { file?: string; line?: number; column?: number }): string => (l.file ? `${path.relative(process.cwd(), l.file)}:${l.line}:${l.column}` : "");

const printFunction = (f: FunctionReport, verbose: boolean): void => {
  const proved = f.goals.filter((g) => g.status === "proved").length;
  const badge = {
    verified: color("green", "✓ verified   "), trusted: color("yellow", "! trusted    "), conditional: color("yellow", "~ conditional"),
    failed: color("red", "✗ not proved "), unsupported: color("red", "✗ unsupported"),
  }[f.status];
  const notes = [f.kind === "spec" ? "spec" : f.status === "trusted" ? "body not checked" : `${proved}/${f.goals.length} goals`];
  if (f.kind === "code" && f.status !== "trusted" && f.status !== "unsupported") notes.push(f.terminates ? "total" : "termination not claimed");
  console.log(`${badge} ${color("bold", f.name)}  ${color("dim", `${notes.join(", ")}  ${at(f)}`)}`);
  if (f.error) console.log(`    ${at(f.error)}  ${f.error.message}`);
  if (f.status === "conditional") console.log(`    relies on unverified: ${f.reliesOn.join(", ")}`);
  for (const a of f.assumptions) console.log(color("yellow", `    assumed without proof: ${a.text}  ${at(a)}`));
  for (const g of f.goals) {
    if (g.status === "proved") {
      if (verbose) console.log(color("dim", `    ✓ ${g.kind}: ${g.message}`));
      continue;
    }
    console.log(`    ${color("red", g.status === "failed" ? "✗" : "?")} ${g.kind}: ${g.message}`);
    console.log(color("dim", `      ${at(g)}${g.returnLine ? `, for the return on line ${g.returnLine}` : ""}`));
    if (g.detail) console.log(`      ${g.detail}; not proved and not disproved`);
    if (g.counterexample?.length) {
      console.log(`      ${g.concrete ? "counterexample" : "possible counterexample"}: ${g.counterexample.map((c) => `${c.label} = ${c.value}`).join(", ")}`);
      if (!g.concrete) console.log(color("dim", "      Loops and calls are known only by their contracts, so a stronger invariant or ensures may be what is missing."));
    }
  }
};

const printSummary = (r: Report): void => {
  for (const e of r.errors) console.log(`${color("red", "error")} ${at(e)}  ${e.message}`);
  if (!r.functions.length) return;
  const n = (s: string): number => r.functions.filter((f) => f.status === s).length;
  const assumed = r.functions.reduce((k, f) => k + f.assumptions.length, 0);
  const parts = [`${n("verified")} verified`];
  for (const s of ["conditional", "failed", "unsupported", "trusted"]) if (n(s)) parts.push(`${n(s)} ${s === "failed" ? "not proved" : s}`);
  if (assumed) parts.push(`${assumed} assumed`);
  console.log(`\n${r.ok ? color("green", "PASS") : color("red", "FAIL")}  ${parts.join(", ")}`);
  if (r.unchecked.length) console.log(color("dim", `Not checked, no contract: ${r.unchecked.join(", ")}`));
};

const printAudit = (fns: AuditReport[]): void => {
  console.log("\nContract strength: each body was changed in small ways, and the proof re-run");
  for (const f of fns) {
    const sure = f.survivors.filter((s) => s.certain).length;
    const mark = sure ? color("red", "✗") : f.survivors.length ? color("yellow", "?") : color("green", "✓");
    console.log(`${mark} ${color("bold", f.name)}  ${color("dim", `${f.tried ? `${f.caught}/${f.tried} changes caught` : "nothing to change"}${f.equivalent ? `, ${f.equivalent} harmless` : ""}  ${at(f)}`)}`);
    for (const s of f.survivors) {
      console.log(`    ${at(s)}  ${s.source}: '${s.from}' to '${s.to}' still satisfies the contract${s.certain ? "" : " (it may be harmless)"}`);
      if (s.example?.length) console.log(`      yet results differ for ${s.example.map((c) => `${c.label} = ${c.value}`).join(", ")}`);
    }
  }
};

const printDiff = (d: DiffReport, base: string): void => {
  for (const e of d.errors) console.log(`${color("red", "error")} ${at(e)}  ${e.message}`);
  for (const f of d.functions) {
    const mark = f.status === "ok" ? color("green", "✓ holds   ") : f.status === "weaker" ? color("red", "✗ weaker  ") : color("yellow", "? review  ");
    console.log(`${mark} ${color("bold", f.name)}  ${color("dim", f.file ? path.relative(process.cwd(), f.file) : "")}`);
    for (const x of f.findings) {
      console.log(`    ${x.message}`);
      if (x.example?.length) console.log(color("dim", `      for example ${x.example.map((c) => `${c.label} = ${c.value}`).join(", ")}`));
    }
  }
  if (!d.errors.length) console.log(`\n${d.ok ? color("green", "PASS") : color("red", "FAIL")}  ${d.ok ? "every contract" : "not every contract"} is at least as strong as at ${base}`);
};

const main = async (): Promise<number> => {
  const { values: v, positionals } = parseArgs({
    allowPositionals: true,
    options: {
      json: { type: "boolean", default: false }, verbose: { type: "boolean", default: false }, help: { type: "boolean", short: "h" },
      timeout: { type: "string", default: "10000" }, out: { type: "string" }, "dump-smt": { type: "string" },
      guard: { type: "boolean", default: false }, base: { type: "string" },
    },
  });
  const [command, ...paths] = positionals;
  if (v.help) { console.log(HELP); return 0; }
  const timeout = Number(v.timeout);
  if (!["check", "build", "audit", "diff"].includes(command ?? "") || paths.length === 0 || (command === "build" && !v.out) || (command === "diff" && !v.base) || (v.guard && command !== "build") || !(Number.isInteger(timeout) && timeout > 0)) {
    console.error(HELP);
    return 2;
  }
  if (command === "diff") {
    const d = await diff(paths, v.base!, timeout);
    if (v.json) console.log(JSON.stringify(d, null, 2));
    else printDiff(d, v.base!);
    return d.errors.length ? 2 : d.ok ? 0 : 1;
  }
  const report = await verify(paths, { timeout, dumpSmt: v["dump-smt"], onFunction: v.json ? undefined : (f) => printFunction(f, v.verbose) });
  if (command === "audit") {
    if (!v.json) printSummary(report);
    if (!report.ok) {
      if (v.json) console.log(JSON.stringify({ report }, null, 2));
      else console.log("Audit needs a passing check first.");
      return report.errors.length ? 2 : 1;
    }
    const a = await audit(report, Math.min(timeout, 2000));
    if (v.json) console.log(JSON.stringify({ report, audit: a }, null, 2));
    else printAudit(a);
    return a.some((f) => f.survivors.some((s) => s.certain)) ? 1 : 0;
  }
  if (v.json) console.log(JSON.stringify(report, null, 2));
  else printSummary(report);
  if (command === "build") {
    const say = v.json ? console.error : console.log;
    if (report.ok) say(`Wrote ${emit(v.out!, report, v.guard).length} file(s) to ${v.out}`);
    else say(`Nothing was written. Anything already in ${v.out} is from an earlier build.`);
  }
  return report.errors.length ? 2 : report.ok ? 0 : 1;
};

// Z3's worker threads keep the process alive, so exit explicitly once output is flushed.
const finish = (code: number): void => void process.stdout.write("", () => process.exit(code));
main().then(finish, (e: unknown) => {
  console.error(`tsproof: ${e instanceof Error ? e.message : String(e)}`);
  finish(2);
});
