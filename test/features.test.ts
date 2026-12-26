import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { after, test } from "node:test";
import { audit, diff, emit, verify } from "../dist/api.js";
after(() => setTimeout(() => process.exit(), 50));

const root = path.join(import.meta.dirname, "..");
const HEAD = `import { assume, decreases, ensures, forall, type int, requires, spec, total, trusted } from "tsproof";\n`;

/** A throwaway project that depends on this package the way a user's would. */
const project = async <T>(run: (p: { dir: string; write(source: string): string; git(...a: string[]): void }) => Promise<T>): Promise<T> => {
  const dir = fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), "tsproof-")));
  try {
    fs.mkdirSync(path.join(dir, "node_modules"));
    fs.symlinkSync(root, path.join(dir, "node_modules/tsproof"), "dir");
    fs.writeFileSync(path.join(dir, "package.json"), `{"type":"module"}`);
    fs.writeFileSync(path.join(dir, ".gitignore"), "node_modules\n");
    return await run({
      dir,
      write(source) { const f = path.join(dir, "a.ts"); fs.writeFileSync(f, HEAD + source); return f; },
      git(...a) { execFileSync("git", ["-c", "user.name=t", "-c", "user.email=t@example.invalid", "-c", "commit.gpgsign=false", ...a], { cwd: dir, stdio: "pipe" }); },
    });
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
};

test("audit exposes a contract that says too little", () => project(async ({ write }) => {
  const f = write(`export function weak(a: int, b: int): int { total(); ensures((r) => r === a || r === b); return a > b ? a : b; }
export function strong(a: int, b: int): int { total(); ensures((r) => r >= a && r >= b); ensures((r) => r === a || r === b); return a > b ? a : b; }`);
  const r = await verify([f]);
  assert.equal(r.ok, true);
  const [weak, strong] = await audit(r, 2000);
  assert.ok(weak!.survivors.some((s) => s.certain && s.to === "<" && s.example!.length > 0));
  assert.deepEqual(strong!.survivors, []);
  assert.equal(strong!.equivalent, 1); // > and >= pick equal values
}));

const BASE = `function dbl(n: int): int { spec(); return 2 * n; }
export function f(a: int): int { total(); requires(a >= 0 && a <= 100); ensures((r) => r === dbl(a)); return a + a; }`;
const cases: [name: string, now: string, status: string, message?: RegExp][] = [
  ["unchanged", BASE, "ok"],
  ["reworded but equal", BASE.replace("a >= 0 && a <= 100", "!(a < 0) && a < 101").replace("return a + a", "return 2 * a"), "ok"],
  ["stronger on both sides", BASE.replace("a <= 100", "a <= 200").replace("r === dbl(a)", "r === dbl(a) && r >= a"), "ok"],
  ["renamed parameter", BASE.replace("f(a: int)", "f(z: int)").replace("a >= 0 && a <= 100", "z >= 0 && z <= 100").replace("dbl(a)", "dbl(z)").replace("a + a", "z + z"), "ok"],
  ["narrower precondition", BASE.replace("a <= 100", "a <= 50"), "weaker", /asks more of callers/],
  ["looser postcondition", BASE.replace("r === dbl(a)", "r >= a"), "weaker", /no longer promises/],
  ["total removed", BASE.replace("total(); ", ""), "weaker", /termination/],
  ["trusted added", BASE.replace("total(); ", "total(); trusted(); "), "weaker", /no longer checked/],
  ["assume added", BASE.replace("return a + a", "assume(a < 7); return a + a"), "weaker", /without proof/],
  ["contract deleted", `export function f(a: int): int { return a + a; }`, "weaker", /gone/],
  ["signature changed", BASE.replace("f(a: int): int", "f(a: int, b: int): int"), "review", /signature/],
];
test("diff reports exactly the contract changes that lose something", () => project(async ({ dir, write, git }) => {
  write(BASE);
  git("init", "-q");
  git("add", "-A");
  git("commit", "-qm", "base");
  for (const [name, now, status, message] of cases) {
    write(now);
    const d = await diff([dir], "HEAD", 5000);
    assert.deepEqual(d.errors, [], name);
    const f = d.functions.find((x) => x.name === "f")!;
    assert.equal(f.status, status, `${name}: ${JSON.stringify(d.functions)}`);
    if (message) assert.match(f.findings.map((x) => x.message).join("\n"), message, name);
    assert.equal(d.ok, d.functions.every((x) => x.status === "ok"));
  }
  // Same text in the contract, but the definition underneath it moved.
  write(BASE.replace("2 * n", "2 * n + 0 * n + 1").replace("return a + a", "return a + a + 1"));
  const moved = await diff([dir], "HEAD", 5000);
  assert.equal(moved.ok, false);
  assert.equal(moved.functions.find((x) => x.name === "dbl")!.status, "review");
  await assert.rejects(diff([dir], "--output=x", 5000));
}));

test("guards stop untyped callers at the boundary", () => project(async ({ dir, write }) => {
  const f = write(`export interface P { x: int; ok: boolean }
export function first(xs: readonly int[]): int { total(); requires(xs.length > 0 && forall(0, xs.length, (i) => xs[i]! >= 0)); return xs[0]!; }
export function px(p: P): int { total(); return p.x; }
function inner(a: int): int { total(); requires(a > 0); return a; }
export function one(): int { total(); return inner(1); }`);
  const r = await verify([f]);
  assert.equal(r.ok, true, JSON.stringify(r));
  emit(path.join(dir, "out"), r, true);
  const m = await import(path.join(dir, "out/a.js"));
  assert.equal(m.first([3, 4]), 3);
  assert.equal(m.one(), 1);
  assert.throws(() => m.first([]), /RangeError: first: requires/);
  assert.throws(() => m.first([1, -1]), RangeError);
  assert.throws(() => m.first([1.5]), TypeError);
  assert.throws(() => m.first([1, , 2]), TypeError);
  assert.throws(() => m.first("12"), TypeError);
  assert.throws(() => m.px({ x: 1 }), TypeError);
  assert.throws(() => m.px(null), TypeError);
}));

test("guards cover the newer types and shared arguments", () => project(async ({ dir, write }) => {
  const f = write(`import { modifies } from "tsproof";
export interface P { kind: "a" | "b"; n?: int }
export const text = (s: string, x: int | null): int => { total(); return x ?? s.length; };
export const pick = (p: P): boolean => { total(); return p.kind === "a"; };
export const put = (xs: int[], o: { ys: readonly int[] }): void => { total(); modifies(xs); requires(xs.length > 0); xs[0] = 1; };
export class C { constructor(readonly n: int) {} add(k: int): int { total(); requires(k > 0 && k < 9 && this.n > 0 && this.n < 9); return this.n + k; } }`);
  const r = await verify([f]);
  assert.equal(r.ok, true, JSON.stringify(r.errors) + JSON.stringify(r.functions.map((x) => x.error)));
  emit(path.join(dir, "out"), r, true);
  const m = await import(path.join(dir, "out/a.js"));
  assert.equal(m.text("abc", null), 3);
  assert.throws(() => m.text(1, null), TypeError);
  assert.throws(() => m.text("a", undefined), TypeError);
  assert.equal(m.pick({ kind: "a" }), true);
  assert.throws(() => m.pick({ kind: "c" }), TypeError);
  assert.throws(() => m.pick({ kind: "a", n: "1" }), TypeError);
  const xs = [5];
  m.put(xs, { ys: [5] });
  assert.deepEqual(xs, [1]);
  assert.throws(() => m.put(xs, { ys: xs }), /no other argument/);
  assert.equal(new m.C(2).add(3), 5);
  assert.throws(() => new m.C(2).add(-1), RangeError);
}));
