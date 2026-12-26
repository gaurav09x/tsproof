// Every program here is wrong. None may be reported as verified.
import assert from "node:assert/strict";
import { after, test } from "node:test";
import { check } from "./helpers.ts";
after(() => setTimeout(() => process.exit(), 50));

const wrong: Record<string, [source: string, expect: string]> = {
  "false postcondition": [`export function f(a: int): int { ensures((r) => r > a); return a; }`, "ensures"],
  "overflow": [`export function f(a: int): int { ensures((r) => r > a); return a + 1; }`, "overflow"],
  "overflow in a multiplication": [`export function f(a: int): int { total(); return a * a; }`, "overflow"],
  "division by zero": [`export function f(a: int, b: int): int { total(); return Math.floor(a / b); }`, "divisor"],
  "remainder by zero": [`export function f(a: int, b: int): int { total(); return a % b; }`, "divisor"],
  "negative remainder": [`export function f(a: int): int { ensures((r) => r >= 0); return a % 5; }`, "ensures"],
  "0.1 + 0.2": [`export function f(): number { ensures((r) => r === 0.3); return 0.1 + 0.2; }`, "ensures"],
  "NaN is not equal to itself": [`export function f(a: number): number { ensures((r) => r === a); return a; }`, "ensures"],
  "index too large": [`export function f(xs: int[], i: int): int { requires(i >= 0); return xs[i]!; }`, "bounds"],
  "guard on the wrong side": [`export function f(xs: int[], i: int): boolean { total(); return xs[i]! > 0 && i >= 0 && i < xs.length; }`, "bounds"],
  "precondition not met": [`function g(a: int): int { requires(a > 0); return a; } export function f(a: int): int { total(); return g2(a); } function g2(a: int): int { total(); requires(a > 0); return a; }`, "precondition"],
  "callee body is not visible": [`function g(a: int): int { total(); return a; } export function f(a: int): int { ensures((r) => r === a); return g(a); }`, "ensures"],
  "contradictory preconditions": [`export function f(a: int): int { requires(a > 0); requires(a < 0); ensures((r) => r === 42); return a; }`, "vacuous"],
  "invariant false on entry": [`export function f(n: int): int { ensures((r) => r === 5); let i = 0; while (i < n) { invariant(i === 5); i = 5; } return i; }`, "invariant"],
  "invariant not kept": [`export function f(n: int): int { requires(n < 9); let i = 0; while (i < n) { invariant(i === 0); i++; } return i; }`, "invariant"],
  "invariant skipped by continue": [`export function f(n: int): int { requires(n < 9); let k = 0; for (let i = 0; i < n; i++) { invariant(k === 0); if (i === 3) { k = 1; continue; } } return k; }`, "invariant"],
  "loop effect forgotten": [`export function f(n: int): int { ensures((r) => r === 0); requires(n < 9); let k = 0; for (let i = 0; i < n; i++) { invariant(i >= 0); k = 1; } return k; }`, "ensures"],
  "break leaves early": [`export function f(n: int): int { ensures((r) => r >= n); let i = 0; while (i < n) { invariant(i >= 0); if (i === 3) break; i++; } return i; }`, "ensures"],
  "infinite loop claimed total": [`export function f(n: int): int { total(); while (n > 0) { decreases(n); } return n; }`, "decreases"],
  "measure falls without a floor": [`export function f(n: int): int { total(); requires(n < 100); let i = n; while (i !== 5) { invariant(i <= 100 && i > -1000000); decreases(i); if (i > -999999) i--; } return i; }`, "decreases"],
  "endless recursion claimed total": [`export function f(n: int): int { total(); decreases(n); return f(n); }`, "decreases"],
  "mutual recursion claimed total": [`export function f(n: int): int { total(); decreases(n); return g(n); } function g(n: int): int { total(); decreases(n); return f(n); }`, "decreases"],
  "inconsistent spec": [`function s(n: int): int { spec(); decreases(n); return s(n) + 1; } export function f(): int { ensures((r) => s(0) === s(0) + 1); return 0; }`, "decreases"],
  "spec not terminating below zero": [`function s(n: int): int { spec(); decreases(n); return n === 0 ? 0 : s(n - 1); } export function f(): int { ensures((r) => s(3) === 0); return 0; }`, "decreases"],
  "false assert": [`export function f(a: int): void { total(); assert(a > 0); }`, "assert"],
  "reachable throw": [`export function f(a: int): int { total(); if (a > 0) throw new Error("x"); return a; }`, "throw"],
  "branch fact leaking": [`export function f(a: int, b: int): int { ensures((r) => b !== 0); const q = b === 0 ? 0 : a % b; return q; }`, "ensures"],
  "call fact leaking from a branch": [`function no(a: int): int { requires(a > 0); ensures((r) => a > 0); return a; } export function f(a: int): int { ensures((r) => a > 0); const x = a > 0 ? no(a) : 0; return x; }`, "ensures"],
  "shadowed variable": [`export function f(a: int): int { ensures((r) => r === 1); const x = 0; { const x = 1; } return x; }`, "ensures"],
  "reassigned parameter": [`export function f(a: int): int { requires(a < 9); ensures((r) => r === a); a++; return a; }`, "ensures"],
  "wrong field": [`interface P { x: int; y: int } export function f(p: P): P { ensures((r) => r.x === p.x); return { ...p, x: p.y }; }`, "ensures"],
  "switch shares a body across labels": [`export function f(n: int): int { ensures((r) => r === 1); let k = 0; switch (n) { case 0: case 1: k = 2; break; default: k = 1; } return k; }`, "ensures"],
  "switch misses the default": [`export function f(n: int): int { ensures((r) => r === n); let k = 0; switch (n) { case 0: k = 1; break; default: k = 0; } return k; }`, "ensures"],
  "for...of keeps a later element": [`export function f(xs: readonly int[]): int { requires(xs.length > 0); ensures((r) => r === xs[0]!); let s = 0; for (const x of xs) { invariant(true); s = x; } return s; }`, "ensures"],
  "for...of skips the empty case": [`export function f(xs: readonly int[]): int { total(); ensures((r) => r === xs.length); let last = -1; for (const [i, x] of xs.entries()) { invariant(i >= 0 && i <= xs.length); decreases(xs.length - i); last = i; } return last; }`, "ensures"],
};
for (const [name, [source, kind]] of Object.entries(wrong)) {
  test(`rejects: ${name}`, async () => {
    const r = await check(source);
    assert.deepEqual(r.errors, []);
    assert.equal(r.ok, false);
    const bad = r.functions.flatMap((f) => f.goals).filter((g) => g.status !== "proved");
    assert.ok(bad.some((g) => g.kind === kind), JSON.stringify(r.functions, null, 1));
  });
}

const outside: Record<string, string> = {
  "array mutation": `export function f(xs: int[]): int { requires(xs.length > 0); xs[0] = 1; return xs[0]!; }`,
  "object mutation": `interface A { b: int } export function f(a: A, c: A): int { ensures((r) => r === c.b); a.b = 0; return c.b; }`,
  "assignment inside an expression": `export function f(a: int): int { total(); let x = 0; const y = (x = 1) + x; return y; }`,
  "call without a contract": `function g(): int { return 1; } export function f(): int { total(); return g(); }`,
  "int mixed with number": `export function f(a: int, b: number): number { total(); return a + b; }`,
  "number returned as int": `export function f(a: number): int { total(); return a; }`,
  "cast": `export function f(a: number): int { total(); return a as int; }`,
  "int / int": `export function f(a: int): int { total(); return a / 2; }`,
  "record identity": `interface A { b: int } export function f(a: A, c: A): boolean { total(); return a === c; }`,
  "closure": `export function f(a: int): int { total(); const g = () => 1; return a; }`,
  "async": `export async function f(a: int): Promise<int> { total(); return a; }`,
  "shadowed Math": `const Math = { abs: (n: number) => -1 }; export function f(a: int): int { ensures((r) => r >= 0); return Math.abs(a); }`,
  "shared mutable global": `let g = 0; export function f(): int { ensures((r) => r === 0); return g; } export function h(): void { g = 1; }`,
  "total calling non-total": `function g(): int { ensures((r) => true); return 1; } export function f(): int { total(); return g(); }`,
  "total loop with no measure": `export function f(n: int): int { total(); while (n > 0) {} return n; }`,
  "spec called from code": `function s(n: int): int { spec(); return n + 1; } export function f(n: int): int { total(); return s(n); }`,
  "spec with no measure": `function s(n: int): int { spec(); return s(n) + 1; } export function f(): int { ensures((r) => s(0) === 1); return 0; }`,
  "bitwise operator": `export function f(n: int): int { total(); return n | 0; }`,
  "total for...of loop with no measure": `export function f(xs: readonly int[]): int { total(); let s = 0; for (const x of xs) { invariant(true); s = s + x; } return s; }`,
  "xs.entries() without destructuring": `export function f(xs: readonly int[]): int { total(); let n = 0; for (const e of xs.entries()) { invariant(true); n = 1; } return n; }`,
  "same names, wrong library": `export function f(a: int): int { T.total(); T.ensures((r) => r > a); return eval("a"); }`,
};
for (const [name, source] of Object.entries(outside)) {
  test(`refuses to guess: ${name}`, async () => {
    const r = await check(source);
    assert.deepEqual(r.errors, []);
    assert.equal(r.ok, false);
    assert.ok(r.functions.some((f) => f.status === "unsupported"), JSON.stringify(r.functions, null, 1));
  });
}

test("contracts that would be skipped are errors", async () => {
  for (const source of [
    `export class A { m(a: int): int { ensures((r) => r > a); return a; } }`,
    `export function f(a: int): int { const b = a; ensures((r) => r > a); return b; }`,
    `export const o = { f(a: int): int { requires(a > 0); return a; } };`,
    `export const f = (a: int): void => assert(a > 0);`,
  ]) {
    const r = await check(source);
    assert.equal(r.ok, false);
    assert.ok(r.errors.some((e) => e.message.includes("not checked here")), JSON.stringify(r));
  }
});

test("type errors and empty input never pass", async () => {
  assert.equal((await check(`export function f(a: int): int { total(); return "x"; }`)).ok, false);
  assert.equal((await check(`export function f(a: int): int { return a; }`)).ok, false);
});

test("a proof that rests on a failed function is conditional", async () => {
  const r = await check(`function g(a: int): int { ensures((r) => r > a); return a; } export function f(a: int): int { ensures((r) => r > a); return g(a); } export function h(a: int): int { ensures((r) => r > a); return f(a); }`);
  assert.deepEqual(r.functions.map((f) => f.status), ["failed", "conditional", "conditional"]);
});
