import { decreases, ensures, forall, implies, type int, invariant, requires, total } from "tsproof";
import { midpoint } from "./int.ts";

/**
 * Whether items never go down from one to the next.
 * @example isSorted([1, 2, 2, 5])
 */
export const isSorted = (xs: readonly int[]): boolean => {
  total();
  ensures((r) => r === forall(1, xs.length, (i) => xs[i - 1]! <= xs[i]!));
  for (let i = 1; i < xs.length; i++) {
    invariant(1 <= i);
    invariant(forall(1, i, (k) => k >= xs.length || xs[k - 1]! <= xs[k]!));
    decreases(xs.length - i);
    if (xs[i - 1]! > xs[i]!) return false;
  }
  return true;
};

/**
 * Lowest position where `value` can be inserted and keep the array sorted.
 * @example sortedIndex([10, 20, 20, 30], 20)
 */
export const sortedIndex = (xs: readonly int[], value: int): int => {
  total();
  requires(forall(0, xs.length, (j) => forall(0, j, (i) => xs[i]! <= xs[j]!)));
  ensures((r) => 0 <= r && r <= xs.length);
  ensures((r) => forall(0, r, (i) => xs[i]! < value));
  ensures((r) => forall(r, xs.length, (i) => xs[i]! >= value));
  let lo = 0;
  let hi = xs.length;
  while (lo < hi) {
    invariant(0 <= lo && lo <= hi && hi <= xs.length);
    invariant(forall(0, lo, (i) => xs[i]! < value));
    invariant(forall(hi, xs.length, (i) => xs[i]! >= value));
    decreases(hi - lo);
    const mid = midpoint(lo, hi);
    if (xs[mid]! < value) lo = mid + 1;
    else hi = mid;
  }
  return lo;
};

/**
 * Highest position where `value` can be inserted and keep the array sorted.
 * @example sortedLastIndex([10, 20, 20, 30], 20)
 */
export const sortedLastIndex = (xs: readonly int[], value: int): int => {
  total();
  requires(forall(0, xs.length, (j) => forall(0, j, (i) => xs[i]! <= xs[j]!)));
  ensures((r) => 0 <= r && r <= xs.length);
  ensures((r) => forall(0, r, (i) => xs[i]! <= value));
  ensures((r) => forall(r, xs.length, (i) => xs[i]! > value));
  let lo = 0;
  let hi = xs.length;
  while (lo < hi) {
    invariant(0 <= lo && lo <= hi && hi <= xs.length);
    invariant(forall(0, lo, (i) => xs[i]! <= value));
    invariant(forall(hi, xs.length, (i) => xs[i]! > value));
    decreases(hi - lo);
    const mid = midpoint(lo, hi);
    if (xs[mid]! <= value) lo = mid + 1;
    else hi = mid;
  }
  return lo;
};

/**
 * Position of the first item equal to `target` in a sorted array, or -1. Uses binary search.
 * @example sortedIndexOf([10, 20, 30], 30)
 */
export const sortedIndexOf = (xs: readonly int[], target: int): int => {
  total();
  requires(forall(0, xs.length, (j) => forall(0, j, (i) => xs[i]! <= xs[j]!)));
  ensures((r) => -1 <= r && r < xs.length);
  ensures((r) => implies(r >= 0, xs[r]! === target && forall(0, r, (i) => xs[i]! !== target)));
  ensures((r) => implies(r === -1, forall(0, xs.length, (i) => xs[i]! !== target)));
  const i = sortedIndex(xs, target);
  return i < xs.length && xs[i]! === target ? i : -1;
};
