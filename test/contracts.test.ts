import assert from "node:assert/strict";
import { after, test } from "node:test";
import { mismatches } from "./helpers.ts";
after(() => setTimeout(() => process.exit(), 50));

test("contracts that promise nothing are refused, and ones that say something are not", async () => {
  assert.deepEqual(await mismatches(`
interface Box { n: int }
export const bad_trivial_same = (a: int): int => { total(); ensures((r) => r === r); return a; };
export const bad_trivial_type = (xs: int[]): int[] => { total(); fresh(); ensures((r) => r.length >= 0); return [1]; };
export const bad_trivial_bool = (a: int): boolean => { total(); ensures((r) => r || !r); return a > 0; };
export const bad_trivial_given = (a: int): int => { total(); requires(a > 0); ensures(() => a > 0); return a; };
export const bad_trivial_both = (a: int): int => { total(); ensures((r) => r >= r); ensures((r) => r <= r); return a; };
export const bad_trivial_changed = (b: Box): void => { total(); modifies(b); requires(b.n < 9); ensures(() => b.n === b.n); b.n = b.n + 1; };
export const bad_trivial_before = (b: Box): void => { total(); modifies(b); requires(b.n < 9); ensures(() => old(b.n) < 9); b.n = b.n + 1; };
export const ok_nan = (a: number): number => { total(); requires(a === a); ensures((r) => r === r); return a; };
export const ok_oneSaysMore = (xs: int[]): int => { total(); ensures((r) => r >= 0); ensures((r) => r === r); return xs.length; };
export const ok_none = (a: int): int => { total(); return a; };
export const ok_fact = (a: int): void => { total(); requires(a > 1 && a < 1000); ensures(() => a * a > a); };
export const ok_changed = (b: Box): void => { total(); modifies(b); requires(b.n < 9); ensures(() => b.n > old(b.n)); b.n = b.n + 1; };
export const ok_unchanged = (b: Box): void => { total(); modifies(b); ensures(() => b.n === old(b.n)); };
export const ok_order = (xs: int[]): void => { total(); modifies(xs); requires(xs.length === 1); ensures(() => forall(0, xs.length, (i) => xs[i]! === 7)); xs[0] = 7; };`), []);
});
