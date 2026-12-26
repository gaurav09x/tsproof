import type ts from "typescript";

export type Scalar = "int" | "number" | "bool";
export type Sort =
  | { k: Scalar }
  | { k: "void" }
  | { k: "array"; elem: Scalar }
  | { k: "record"; name: string; fields: Record<string, Sort> };

/** A symbolic value. Scalars carry one SMT term; records are flattened into their fields. */
export type Val =
  | { k: Scalar; t: string; lit?: number }
  | { k: "void" }
  | { k: "array"; elem: Scalar; t: string; len: string }
  | { k: "record"; name: string; fields: Record<string, Val> };

/** Raised for anything outside the supported subset. Never swallowed: it fails the function. */
export class Unsupported extends Error {
  node: ts.Node;
  constructor(node: ts.Node, message: string) {
    super(message);
    this.node = node;
  }
}

export const MAX_SAFE = "9007199254740991";
export const smtScalar = (s: Scalar): string => (s === "int" ? "Int" : s === "bool" ? "Bool" : "Float64");
export const smtInt = (n: number): string => (n < 0 ? `(- ${BigInt(-n)})` : `${BigInt(n)}`);
export const inRange = (t: string): string => `(and (<= (- ${MAX_SAFE}) ${t}) (<= ${t} ${MAX_SAFE}))`;

/** Exact bit pattern, so no decimal rounding happens inside the solver. */
export const smtDouble = (n: number): string => {
  if (Number.isNaN(n)) return "(_ NaN 11 53)";
  const view = new DataView(new ArrayBuffer(8));
  view.setFloat64(0, n);
  const bits = view.getBigUint64(0).toString(2).padStart(64, "0");
  return `(fp #b${bits[0]} #b${bits.slice(1, 12)} #b${bits.slice(12)})`;
};

export const showSort = (s: Sort | Val): string => {
  if (s.k === "array") return `${s.elem}[]`;
  if (s.k === "record") return s.name;
  return s.k === "bool" ? "boolean" : s.k;
};

export const and = (xs: string[]): string => (xs.length === 0 ? "true" : xs.length === 1 ? xs[0]! : `(and ${xs.join(" ")})`);

/** Definitions of JavaScript operators whose SMT-LIB namesakes behave differently. */
export const PRELUDE = `
(define-fun js_floordiv ((a Int) (b Int)) Int (ite (> b 0) (div a b) (div (- a) (- b))))
(define-fun js_ceildiv ((a Int) (b Int)) Int (- (js_floordiv (- a) b)))
(define-fun js_truncdiv ((a Int) (b Int)) Int (ite (>= a 0) (div a b) (- (div (- a) b))))
(define-fun js_rem ((a Int) (b Int)) Int (ite (>= a 0) (mod a b) (- (mod (- a) b))))
(define-fun js_fmin ((a Float64) (b Float64)) Float64
  (ite (or (fp.isNaN a) (fp.isNaN b)) (_ NaN 11 53)
  (ite (fp.eq a b) (ite (fp.isNegative a) a b) (ite (fp.lt a b) a b))))
(define-fun js_fmax ((a Float64) (b Float64)) Float64
  (ite (or (fp.isNaN a) (fp.isNaN b)) (_ NaN 11 53)
  (ite (fp.eq a b) (ite (fp.isNegative a) b a) (ite (fp.gt a b) a b))))
`;
