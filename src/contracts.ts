/**
 * The contract vocabulary. These are ordinary functions so that annotated code
 * still type-checks and runs under any TypeScript toolchain. At run time they do
 * nothing: all checking happens in `tsproof check`, and `tsproof build` erases them.
 */

/** An integer in the safe range, -(2^53-1) to 2^53-1. The verifier proves arithmetic stays inside it. */
export type int = number;

/** Precondition. Every verified caller must prove it; the body may rely on it. */
export const requires = (_condition: boolean): void => {};

/** Postcondition over the return value: `ensures((r) => r >= 0)`. */
export const ensures = (_predicate: (result: any) => boolean): void => {};

/** Fact that holds each time the loop condition is about to be evaluated. Goes at the top of a loop body. */
export const invariant = (_condition: boolean): void => {};

/** Integer measure that stays non-negative and strictly falls on each iteration or recursive call. */
export const decreases = (_measure: int): void => {};

/** The function always terminates. Loops and recursion then need `decreases`. */
export const total = (): void => {};

/** Proof-only function over unbounded integers. Only contracts may call it. */
export const spec = (): void => {};

/** The body is not checked; the contract is taken as an axiom and listed in the report. */
export const trusted = (): void => {};

/** The arrays or objects (parameters, or `this`) that the function may change. Nothing else passed in may be the same object. */
export const modifies = (..._targets: unknown[]): void => {};

/** The result is a new array or object that nothing else refers to, so a caller may change it. */
export const fresh = (): void => {};

/** The value when the function was called: `ensures(() => xs.length === old(xs).length)`. Contracts only. */
export const old = <T>(value: T): T => value;

/** Prove a fact here, then use it below. */
export const assert = (_condition: boolean): void => {};

/** Take a fact without proof. Listed in the report as an assumption. */
export const assume = (_condition: boolean): void => {};

/** True when `p` holds for every integer i with lo <= i < hi. Contracts only. */
export const forall = (_lo: int, _hi: int, _p: (i: int) => boolean): boolean => {
  return true;
};

/** True when `p` holds for some integer i with lo <= i < hi. Contracts only. */
export const exists = (_lo: int, _hi: int, _p: (i: int) => boolean): boolean => {
  return true;
};

/**
 * Position of the current item in the innermost for...of loop. In an invariant, that is the number
 * of items already handled. Contracts only.
 */
export const index = (): int => 0;

/** Logical implication. Contracts only. */
export const implies = (p: boolean, q: boolean): boolean => {
  return !p || q;
};
