# tsproof

Contracts for TypeScript, checked by proof: a verifier built on the TypeScript compiler API and Z3.

You say what a function needs and what it promises. `tsproof` proves the promise for every allowed input, or shows you an input that breaks it.

> **Status: early (0.1).** It covers a small, pure subset of TypeScript and has not been independently reviewed. Anything outside the subset is refused, not guessed at.

## Try it

Needs Node 22.18 or later.

```sh
npm install --save-dev tsproof
```

```ts
// max.ts
import { ensures, type int, total } from "tsproof";

export const max = (a: int, b: int): int => {
  total();
  ensures((r) => r >= a && r >= b);
  ensures((r) => r === a || r === b);
  return a < b ? a : b; // wrong way round
};
```

```console
$ npx tsproof check max.ts
✗ not proved  max  1/2 goals, total  max.ts:4:20
    ✗ ensures: r >= a && r >= b
      max.ts:6:18, for the return on line 8
      counterexample: a = -1, b = 0, result = -1
```

Fix the comparison and it reports `✓ verified`. More in [examples/verified](examples/verified), including binary search, and [examples/broken](examples/broken).

## Commands

| Command | What it does |
| --- | --- |
| `tsproof check src` | Proves every contract. Exit code 0 only if all of them hold. |
| `tsproof build src --out dist` | Checks, then writes JavaScript with the contracts erased. Writes nothing if a proof fails. |
| `tsproof build src --out dist --guard` | Also makes exported functions check argument types and `requires` at run time. |
| `tsproof audit src` | Finds contracts that are too weak to notice a changed body. |
| `tsproof diff src --base main` | Fails if any contract is weaker than at a git ref. |

Options: `--json`, `--verbose`, `--timeout MS`, `--dump-smt DIR`. Exit codes: 0 passed, 1 not passed, 2 could not run.

## Writing contracts

Contracts are ordinary function calls at the top of a top-level function, so your editor and compiler already understand them.

| Contract | Meaning |
| --- | --- |
| `requires(p)` | Callers must prove `p`. The body may rely on it. |
| `ensures((r) => p)` | `p` holds for the returned value `r`. |
| `total()` | The function always terminates. |
| `decreases(n)` | An integer that never goes below 0 and falls on each loop pass or recursive call. Not needed for `for...of`. |
| `invariant(p)` | Holds every time a loop condition is evaluated. Goes first in the loop body. |
| `assert(p)` | Prove `p` here, then use it. |
| `spec()` | A proof-only function that contracts can call. |
| `index()` | Position of the current item in a `for...of` loop. In an `invariant`, the number of items already handled. |
| `forall(lo, hi, (i) => p)`, `exists(…)`, `implies(p, q)` | For use inside contracts. |
| `assume(p)`, `trusted()` | Accept a fact, or a whole function, without proof. Always listed in the report. |

Without `total()`, a postcondition means "if this returns, then…".

### `int` and `number`

- `number` is a real IEEE double, so `NaN`, infinities and rounding all count. `r >= a` is false when `a` is `NaN`, and the proof will say so.
- `int` is an integer that doubles hold exactly. Every `+`, `-` and `*` must be proved to stay within ±(2^53 - 1), and divisors must be proved non-zero. Divide with `Math.floor(a / b)`, `Math.trunc` or `Math.ceil`.

The two don't mix, apart from literals. Inside contracts, `int` arithmetic is exact and unbounded.

## Proved utilities

`tsproof/std` has 26 small functions for integers and integer arrays. Each one is proved to do what its contract says, for every allowed input.

```ts
import { clamp, indexOf, sortedIndex, sum } from "tsproof/std";

sum([3, 4, 5]); // 12
sortedIndex([10, 20, 30], 25); // 2
```

They run as plain JavaScript and load nothing else, and you can use them with or without contracts of your own. In a verified function, you can rely on everything they promise. Import from `tsproof/std/int`, `/array` or `/sorted` if you prefer a single group.

[See every function and its contract](std/README.md). What a function `requires` is proved for verified callers but not checked at run time.

## Beyond proving

Three things a passing proof does not tell you:

**Is the contract worth anything?** `audit` makes small changes to each body, such as `>` to `<`, and proves it again. If the changed body still passes but returns something different, the contract has a hole:

```console
✗ pick  0/2 changes caught, 1 harmless
    a > b: '>' to '<' still satisfies the contract
      yet results differ for a = 0, b = -1
```

**Did someone weaken it to get a pass?** This matters when an AI agent writes both the code and the contract. `diff` asks the solver, not a text comparison, so rewording a contract is fine and loosening it is not. It also flags a removed `total()` and an added `assume` or `trusted`. Run it in CI against your main branch.

**What if the caller isn't checked?** Proofs cover verified callers only. `--guard` protects exported functions from everyone else. A guard runs its `requires` in full on each call, so one with nested `forall` can cost more than the function itself. Guards use ordinary JavaScript arithmetic.

## What is supported

Top-level functions over `int`, `number`, `boolean`, arrays of those, and plain records; `let`/`const`, `if`, `switch`, `while`, `for`, `for...of` over arrays, `break`, `continue`, recursion, calls to other functions with contracts, and a few `Math` and `Number` functions.

Not supported, and reported as an error if used in a verified function: changing objects or arrays, strings, classes, closures, async code, generics, unions, optional fields, bitwise operators, and calls to functions with no contract.

## What a pass relies on

- tsproof's model of JavaScript. The tests compare its operators with the real engine, but the translation itself is not proved.
- Z3, the TypeScript compiler and your JavaScript engine.
- Your contracts. A proof shows that code meets its contract, not that the contract says what you meant.
- Everything listed as `assume` or `trusted`. Trusted functions must not change their arguments.
- Ordinary conditions at run time: enough stack and memory, no replaced built-ins such as `Math.max`, no getters or proxies posing as plain data, and arguments of the declared types (or `--guard`).

If Z3 can't decide a goal in time, the result is "not proved", never a pass. A stronger `invariant`, or an `assert` as a stepping stone, usually helps.

## Development

```sh
npm install
npm test
```

`src/frontend.ts` reads contracts, `src/vcgen.ts` turns functions into goals, and `src/solver.ts` asks Z3. `test/soundness.test.ts` holds wrong programs that must never pass; add one whenever you extend the subset.

## License

Apache-2.0
