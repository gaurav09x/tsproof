import ts from "typescript";
import { type Fn, type Project, contractName, resolveSymbol, sortOf } from "./frontend.ts";
import {
  type Scalar, type Sort, type Val, MAX_SAFE, Unsupported, and, inRange, showSort, smtDouble, smtInt, smtScalar,
} from "./values.ts";

export interface Obligation {
  kind: string;
  message: string;
  node: ts.Node;
  facts: string[];
  goal: string;
  /** Terms worth showing when the goal fails. */
  show: { label: string; val: Val }[];
  /** The path went through a loop or call summary, so a model may not be a reachable run. */
  summarized: boolean;
  via?: ts.Node;
}

export interface FnGoals {
  fn: Fn;
  obligations: Obligation[];
  /** Preconditions, checked for satisfiability so that a contradiction cannot prove everything. */
  pre?: string[];
  decls: Map<string, string>;
  assumptions: ts.Node[];
  deps: Set<Fn>;
  error?: Unsupported;
}

export interface SpecDef { fn: Fn; name: string; declare: string; define: string }

export interface State { env: Map<ts.Symbol, Val>; facts: string[]; summarized: boolean }
interface Outcome { how: "next" | "return" | "break" | "continue"; st: State; val?: Val; node?: ts.Node }

const MAX_PATHS = 1000;
const fork = (s: State): State => ({ env: new Map(s.env), facts: [...s.facts], summarized: s.summarized });
const K = ts.SyntaxKind;
const COMPOUND = new Map<ts.SyntaxKind, ts.SyntaxKind>([
  [K.PlusEqualsToken, K.PlusToken], [K.MinusEqualsToken, K.MinusToken], [K.AsteriskEqualsToken, K.AsteriskToken],
  [K.SlashEqualsToken, K.SlashToken], [K.PercentEqualsToken, K.PercentToken],
]);

const strip = (e: ts.Expression): ts.Expression => {
  // `x!` is erased at run time, and no value in the model can be null or undefined.
  while (ts.isParenthesizedExpression(e) || ts.isNonNullExpression(e)) e = e.expression;
  return e;
};

/** Shared by all generators, so terms from two versions of a program can meet in one goal. */
let counter = 0;

/** A deliberate small change to one spot in a body, used to test whether a contract notices. */
export interface Mutation { node: ts.Node; from: string; to: string; op?: ts.SyntaxKind; literal?: number; call?: string }

const SWAPS: [ts.SyntaxKind, ts.SyntaxKind][] = [
  [K.LessThanToken, K.LessThanEqualsToken], [K.LessThanEqualsToken, K.LessThanToken],
  [K.GreaterThanToken, K.GreaterThanEqualsToken], [K.GreaterThanEqualsToken, K.GreaterThanToken],
  [K.LessThanToken, K.GreaterThanToken], [K.GreaterThanToken, K.LessThanToken],
  [K.PlusToken, K.MinusToken], [K.MinusToken, K.PlusToken], [K.AsteriskToken, K.PlusToken],
  [K.EqualsEqualsEqualsToken, K.ExclamationEqualsEqualsToken], [K.ExclamationEqualsEqualsToken, K.EqualsEqualsEqualsToken],
  [K.AmpersandAmpersandToken, K.BarBarToken], [K.BarBarToken, K.AmpersandAmpersandToken],
];

export const mutations = (p: Project, fn: Fn): Mutation[] => {
  const out: Mutation[] = [];
  const visit = (n: ts.Node): void => {
    if (contractName(p.checker, n)) return;
    if (ts.isBinaryExpression(n)) {
      const op = COMPOUND.get(n.operatorToken.kind) ?? n.operatorToken.kind;
      for (const [a, b] of SWAPS) if (a === op) out.push({ node: n, op: b, from: ts.tokenToString(a)!, to: ts.tokenToString(b)! });
    } else if (ts.isNumericLiteral(n) && Number.isSafeInteger(Number(n.text) + 1)) {
      out.push({ node: n, literal: Number(n.text) + 1, from: n.text, to: String(Number(n.text) + 1) });
    } else if (ts.isPropertyAccessExpression(n) && ts.isCallExpression(n.parent) && (n.name.text === "min" || n.name.text === "max")) {
      const to = n.name.text === "min" ? "max" : "min";
      out.push({ node: n, call: to, from: n.name.text, to });
    }
    ts.forEachChild(n, visit);
  };
  fn.body.forEach(visit);
  return out;
};

export class Generator {
  p: Project;
  specs = new Map<Fn, SpecDef>();
  private specStack = new Set<Fn>();
  private recursive: Map<Fn, Set<Fn>>;
  mutation?: Mutation;

  constructor(p: Project) {
    this.p = p;
    this.recursive = this.recursionGroups();
  }

  /** For each function, the functions that can call back into it. */
  private recursionGroups(): Map<Fn, Set<Fn>> {
    const calls = new Map<Fn, Set<Fn>>();
    for (const fn of this.p.fns.values()) {
      const out = new Set<Fn>();
      const visit = (n: ts.Node): void => {
        if (ts.isCallExpression(n)) {
          const s = resolveSymbol(this.p.checker, n.expression);
          const target = s && this.p.fns.get(s);
          if (target) out.add(target);
        }
        ts.forEachChild(n, visit);
      };
      visit(fn.node);
      calls.set(fn, out);
    }
    const reach = (from: Fn): Set<Fn> => {
      const seen = new Set<Fn>();
      const todo = [...calls.get(from)!];
      while (todo.length) {
        const f = todo.pop()!;
        if (!seen.has(f)) { seen.add(f); todo.push(...calls.get(f)!); }
      }
      return seen;
    };
    const reached = new Map([...calls.keys()].map((f) => [f, reach(f)] as const));
    return new Map([...calls.keys()].map((f) => [f, new Set([...reached.get(f)!].filter((g) => reached.get(g)!.has(f)))]));
  }

  sameGroup(a: Fn, b: Fn): boolean { return this.recursive.get(a)!.has(b); }

  fresh(base: string): string { return `${base.replace(/[^A-Za-z0-9_]/g, "_")}!${counter++}`; }

  goals(fn: Fn): FnGoals {
    const out: FnGoals = { fn, obligations: [], decls: new Map(), assumptions: [], deps: new Set() };
    if (fn.error) { out.error = fn.error; return out; }
    try {
      if (fn.spec) this.specFor(fn, fn.node, out);
      else new Exec(this, fn, out).run();
    } catch (e) {
      if (!(e instanceof Unsupported)) throw e;
      out.error = e;
    }
    return out;
  }

  /**
   * Goals saying that the mutated body returns what the original does, whatever the input.
   * Undefined when a loop or call summary hides the exact result.
   */
  sameResult(fn: Fn, m: Mutation): FnGoals | undefined {
    const out: FnGoals = { fn, obligations: [], decls: new Map(), assumptions: [], deps: new Set() };
    const a = new Exec(this, fn, out);
    a.run();
    const b = new Exec(this, fn, out);
    this.mutation = m;
    try { b.run(a.entry); } finally { this.mutation = undefined; }
    if ([...a.outcomes, ...b.outcomes].some((o) => o.st.summarized)) return undefined;
    out.obligations = [];
    for (const x of a.outcomes) for (const y of b.outcomes) {
      const st: State = { env: x.st.env, facts: [...x.st.facts, ...y.st.facts], summarized: false };
      a.prove("same", "same result", fn.node, a.identical(x.val!, y.val!), st);
    }
    return out;
  }

  specFor(fn: Fn, at: ts.Node, out?: FnGoals): SpecDef {
    const known = this.specs.get(fn);
    if (known && !out) return known;
    if (fn.error) throw new Unsupported(at, `spec function '${fn.name}' is not usable: ${fn.error.message}`);
    if (this.specStack.has(fn)) throw new Unsupported(at, "mutually recursive spec functions are not supported");
    this.specStack.add(fn);
    try {
      const body = fn.body[0];
      if (fn.body.length !== 1 || !body || !ts.isReturnStatement(body) || !body.expression) {
        throw new Unsupported(fn.node, "a spec function body must be a single return statement");
      }
      const goals: FnGoals = out ?? { fn, obligations: [], decls: new Map(), assumptions: [], deps: new Set() };
      const ex = new Exec(this, fn, goals);
      const st: State = { env: new Map(), facts: [], summarized: false };
      const args: string[] = [];
      for (const p of fn.params) {
        if (p.sort.k === "record" || p.sort.k === "void") throw new Unsupported(fn.node, "spec parameters must be scalars or arrays");
        const t = this.fresh(p.name);
        const bind = (name: string, sort: string): string => {
          goals.decls.set(name, sort);
          args.push(`(${name} ${sort})`);
          return name;
        };
        if (p.sort.k === "array") {
          const v: Val = { k: "array", elem: p.sort.elem, t: bind(t, `(Array Int ${smtScalar(p.sort.elem)})`), len: bind(`${t}_len`, "Int") };
          st.env.set(p.symbol, v);
        } else st.env.set(p.symbol, { k: p.sort.k, t: bind(t, smtScalar(p.sort.k)) });
      }
      if (fn.ret.k === "record" || fn.ret.k === "array" || fn.ret.k === "void") {
        throw new Unsupported(fn.node, "a spec function must return int, number or boolean");
      }
      const name = known?.name ?? this.fresh(`spec_${fn.name}`);
      const ret = smtScalar(fn.ret.k);
      ex.specSelf = { fn, name };
      ex.entry = new Map(st.env);
      const v = ex.coerce(ex.eval(body.expression, st, { contract: true, quant: false, specBody: true }), fn.ret, body.expression);
      const def: SpecDef = {
        fn, name,
        declare: `(declare-fun ${name} (${args.map((a) => a.slice(a.indexOf(" ") + 1, -1)).join(" ")}) ${ret})`,
        define: `(define-fun-rec ${name} (${args.join(" ")}) ${ret} ${(v as { t: string }).t})`,
      };
      if (!known) this.specs.set(fn, def); // Insertion order is dependency order.
      return known ?? def;
    } finally {
      this.specStack.delete(fn);
    }
  }
}

interface Mode {
  /** Contract arithmetic is over unbounded integers and raises no obligations. */
  contract: boolean;
  /** Inside forall/exists, where terms mention a bound variable and cannot become path facts. */
  quant: boolean;
  specBody?: boolean;
}
const CODE: Mode = { contract: false, quant: false };
export const CONTRACT: Mode = { contract: true, quant: false };

export class Exec {
  g: Generator;
  fn: Fn;
  out: FnGoals;
  entry = new Map<ts.Symbol, Val>();
  entryMeasure?: string;
  specSelf?: { fn: Fn; name: string };
  outcomes: Outcome[] = [];
  private checker: ts.TypeChecker;

  constructor(g: Generator, fn: Fn, out: FnGoals) {
    this.g = g;
    this.fn = fn;
    this.out = out;
    this.checker = g.p.checker;
  }

  run(inputs?: Map<ts.Symbol, Val>): void {
    const { fn } = this;
    const st: State = { env: new Map(), facts: [], summarized: false };
    for (const p of fn.params) st.env.set(p.symbol, inputs?.get(p.symbol) ?? this.freshVal(p.sort, p.name, st));
    this.entry = new Map(st.env);
    for (const r of fn.requires) st.facts.push(this.bool(r, st, CONTRACT));
    this.out.pre = [...st.facts];
    if (fn.decreases) this.entryMeasure = this.int(fn.decreases, st, CONTRACT);
    if (fn.trusted) {
      // Still translate the clauses so a malformed axiom is reported here.
      const s = fork(st);
      this.assumeEnsures(fn, this.entry, this.freshVal(fn.ret, "result", s), s);
      return;
    }
    let outcomes: Outcome[];
    if (ts.isBlock(fn.node.body!)) outcomes = this.block(fn.body, st);
    else throw new Unsupported(fn.node, "a verified function needs a block body");
    this.outcomes = outcomes;
    for (const o of outcomes) {
      if (o.how === "next") {
        if (fn.ret.k !== "void") {
          // The goal above already fails this path; there is no result to state postconditions about.
          this.prove("return", "every path returns a value", fn.node, "false", o.st);
          o.val = { k: "void" };
          continue;
        }
        o.val = { k: "void" };
      }
      for (const e of fn.ensures) {
        const env = new Map(this.entry);
        const r = e.parameters[0];
        if (r) env.set(this.checker.getSymbolAtLocation(r.name)!, o.val!);
        const s: State = { ...o.st, env };
        const goal = this.bool(e.body as ts.Expression, s, CONTRACT);
        this.prove("ensures", e.body.getText(), e.body, goal, s, o.node, [{ label: "result", val: o.val! }]);
      }
    }
  }

  // ---- helpers ----

  /** Same result for a caller: NaN matches NaN, and 0 matches -0 as it does under ===. */
  identical(a: Val, b: Val): string {
    if (a.k === "record" && b.k === "record") return `(and true ${Object.keys(a.fields).map((f) => this.identical(a.fields[f]!, b.fields[f]!)).join(" ")})`;
    if (a.k === "array" && b.k === "array") return `(and (= ${a.t} ${b.t}) (= ${a.len} ${b.len}))`;
    if (a.k === "number" && b.k === "number") return `(or (= ${a.t} ${b.t}) (fp.eq ${a.t} ${b.t}))`;
    return a.k === "void" || b.k === "void" ? "true" : `(= ${(a as { t: string }).t} ${(b as { t: string }).t})`;
  }

  prove(kind: string, message: string, node: ts.Node, goal: string, st: State, via?: ts.Node, extra: Obligation["show"] = []): void {
    const show: Obligation["show"] = [];
    for (const [s, val] of this.entry) show.push({ label: s.name, val });
    for (const [s, val] of st.env) {
      const before = this.entry.get(s);
      if (before === val) continue;
      if (extra.length === 0 || before) show.push({ label: before ? `${s.name} (now)` : s.name, val });
    }
    this.out.obligations.push({ kind, message, node, goal, facts: [...st.facts], show: [...show, ...extra], summarized: st.summarized, via });
    st.facts.push(goal);
  }

  freshVal(sort: Sort, name: string, st: State): Val {
    if (sort.k === "void") return { k: "void" };
    if (sort.k === "record") {
      const fields = Object.entries(sort.fields).map(([f, s]) => [f, this.freshVal(s, `${name}_${f}`, st)] as const);
      return { k: "record", name: sort.name, fields: Object.fromEntries(fields) };
    }
    const t = this.g.fresh(name);
    if (sort.k === "array") {
      this.out.decls.set(t, `(Array Int ${smtScalar(sort.elem)})`);
      this.out.decls.set(`${t}_len`, "Int");
      st.facts.push(`(<= 0 ${t}_len 4294967295)`);
      return { k: "array", elem: sort.elem, t, len: `${t}_len` };
    }
    this.out.decls.set(t, smtScalar(sort.k));
    if (sort.k === "int") st.facts.push(inRange(t));
    return { k: sort.k, t };
  }

  coerce(v: Val, to: Sort, at: ts.Node): Val {
    const fail = (): never => {
      const hint = v.k === "int" && to.k === "number" ? " (int and number are modelled differently and are not mixed; use one of them throughout)"
        : v.k === "number" && to.k === "int" ? " (declare it as int if it is always a safe integer)" : "";
      throw new Unsupported(at, `expected ${showSort(to)}, found ${showSort(v)}${hint}`);
    };
    if (v.k === "int" && to.k === "number" && v.lit !== undefined) return { k: "number", t: smtDouble(v.lit) };
    if (v.k !== to.k) return fail();
    if (v.k === "array" && to.k === "array" && v.elem !== to.elem) return fail();
    if (v.k === "record" && to.k === "record") {
      const want = Object.keys(to.fields);
      if (want.length !== Object.keys(v.fields).length) return fail();
      const fields = want.map((f) => {
        const x = Object.hasOwn(v.fields, f) ? v.fields[f] : undefined;
        return [f, x ? this.coerce(x, to.fields[f]!, at) : fail()] as const;
      });
      return { k: "record", name: to.name, fields: Object.fromEntries(fields) };
    }
    return v;
  }

  sortOfVal(v: Val): Sort {
    if (v.k === "record") {
      return { k: "record", name: v.name, fields: Object.fromEntries(Object.entries(v.fields).map(([f, x]) => [f, this.sortOfVal(x)])) };
    }
    return v.k === "array" ? { k: "array", elem: v.elem } : { k: v.k };
  }

  bool(e: ts.Expression, st: State, m: Mode): string {
    const v = this.eval(e, st, m);
    if (v.k !== "bool") throw new Unsupported(e, `expected a boolean condition, found ${showSort(v)}; truthiness is not supported`);
    return v.t;
  }

  int(e: ts.Expression, st: State, m: Mode): string {
    return (this.coerce(this.eval(e, st, m), { k: "int" }, e) as { t: string }).t;
  }

  /** Evaluate under a condition; facts learned inside only hold when it does. */
  under<T>(cond: string, st: State, f: (s: State) => T): T {
    const s = fork(st);
    s.facts.push(cond);
    const n = s.facts.length;
    const r = f(s);
    for (const x of s.facts.slice(n)) st.facts.push(`(=> ${cond} ${x})`);
    st.summarized ||= s.summarized;
    return r;
  }

  /** Bring two values to one sort, turning a literal into a double if the other side is one. */
  unify(a: Val, b: Val, at: ts.Node): [Val, Val] {
    if (a.k === "number" && b.k === "int") return [a, this.coerce(b, a, at)];
    if (a.k === "int" && b.k === "number") return [this.coerce(a, b, at), b];
    return [a, this.coerce(b, this.sortOfVal(a), at)];
  }

  ite(c: string, a0: Val, b0: Val, at: ts.Node): Val {
    const [a, b] = this.unify(a0, b0, at);
    if (a.k === "void" || b.k === "void") return a;
    if (a.k === "record" && b.k === "record") {
      return { ...a, fields: Object.fromEntries(Object.keys(a.fields).map((f) => [f, this.ite(c, a.fields[f]!, b.fields[f]!, at)])) };
    }
    if (a.k === "array" && b.k === "array") return { ...a, t: `(ite ${c} ${a.t} ${b.t})`, len: `(ite ${c} ${a.len} ${b.len})` };
    return { k: a.k as Scalar, t: `(ite ${c} ${(a as { t: string }).t} ${(b as { t: string }).t})` };
  }

  isGlobal(e: ts.Expression, name: string): boolean {
    if (!ts.isIdentifier(e) || e.text !== name) return false;
    const decls = resolveSymbol(this.checker, e)?.declarations ?? [];
    // `undefined`-style globals have no declaration; the rest must come from the standard library.
    return decls.length > 0 && decls.every((d) => this.g.p.program.isSourceFileDefaultLibrary(d.getSourceFile()));
  }

  // ---- expressions ----

  eval(e0: ts.Expression, st: State, m: Mode): Val {
    const e = strip(e0);
    if (ts.isNumericLiteral(e)) {
      const mut = this.g.mutation;
      const n = mut?.node === e ? mut.literal! : Number(e.text);
      return Number.isSafeInteger(n) ? { k: "int", t: smtInt(n), lit: n } : { k: "number", t: smtDouble(n) };
    }
    if (e.kind === K.TrueKeyword) return { k: "bool", t: "true" };
    if (e.kind === K.FalseKeyword) return { k: "bool", t: "false" };
    if (ts.isIdentifier(e)) return this.identifier(e, st, m);
    if (ts.isPrefixUnaryExpression(e)) {
      if (e.operator === K.ExclamationToken) return { k: "bool", t: `(not ${this.bool(e.operand, st, m)})` };
      if (e.operator === K.MinusToken) {
        const v = this.eval(e.operand, st, m);
        if (v.k === "int") return v.lit !== undefined ? { k: "int", t: smtInt(-v.lit), lit: -v.lit } : { k: "int", t: `(- ${v.t})` };
        if (v.k === "number") return { k: "number", t: `(fp.neg ${v.t})` };
      }
      throw new Unsupported(e, `'${e.getText()}' is not supported here`);
    }
    if (ts.isConditionalExpression(e)) {
      const c = this.bool(e.condition, st, m);
      const a = this.under(c, st, (s) => this.eval(e.whenTrue, s, m));
      const b = this.under(`(not ${c})`, st, (s) => this.eval(e.whenFalse, s, m));
      return this.ite(c, a, b, e);
    }
    if (ts.isBinaryExpression(e)) return this.binary(e, st, m);
    if (ts.isPropertyAccessExpression(e)) {
      if (e.questionDotToken) throw new Unsupported(e, "optional chaining is not supported");
      if (this.isGlobal(e.expression, "Number") && (e.name.text === "MAX_SAFE_INTEGER" || e.name.text === "MIN_SAFE_INTEGER")) {
        return e.name.text[1] === "A" ? { k: "int", t: MAX_SAFE, lit: Number(MAX_SAFE) } : { k: "int", t: `(- ${MAX_SAFE})`, lit: -Number(MAX_SAFE) };
      }
      const o = this.eval(e.expression, st, m);
      if (o.k === "array" && e.name.text === "length") return { k: "int", t: o.len };
      if (o.k === "record" && Object.hasOwn(o.fields, e.name.text)) return o.fields[e.name.text]!;
      throw new Unsupported(e, `property '${e.name.text}' of ${showSort(o)} is not supported`);
    }
    if (ts.isElementAccessExpression(e)) {
      if (e.questionDotToken) throw new Unsupported(e, "optional chaining is not supported");
      const a = this.eval(e.expression, st, m);
      if (a.k !== "array") throw new Unsupported(e, "only arrays can be indexed");
      const i = this.int(e.argumentExpression, st, m);
      if (!m.contract) this.prove("bounds", `index in range: ${e.getText()}`, e, `(and (<= 0 ${i}) (< ${i} ${a.len}))`, st);
      const t = `(select ${a.t} ${i})`;
      if (a.elem === "int" && !m.quant && !m.specBody) st.facts.push(inRange(t));
      return { k: a.elem, t };
    }
    if (ts.isObjectLiteralExpression(e)) return this.object(e, st, m);
    if (ts.isCallExpression(e)) return this.call(e, st, m);
    throw new Unsupported(e, `${K[e.kind]} is not in the verified subset`);
  }

  identifier(e: ts.Identifier, st: State, m: Mode): Val {
    const s = resolveSymbol(this.checker, e);
    const v = s && st.env.get(s);
    if (v) return v;
    if (this.isGlobal(e, "NaN")) return { k: "number", t: "(_ NaN 11 53)" };
    if (this.isGlobal(e, "Infinity")) return { k: "number", t: "(_ +oo 11 53)" };
    const d = s?.declarations?.[0];
    if (d && ts.isVariableDeclaration(d) && ts.isSourceFile(d.parent.parent.parent) && d.parent.flags & ts.NodeFlags.Const && d.initializer) {
      let lit = strip(d.initializer);
      if (ts.isPrefixUnaryExpression(lit)) lit = strip(lit.operand);
      if (ts.isNumericLiteral(lit) || lit.kind === K.TrueKeyword || lit.kind === K.FalseKeyword) {
        const c = this.eval(d.initializer, st, m);
        return d.type ? this.coerce(c, sortOf(this.checker, d.type), d) : c;
      }
    }
    throw new Unsupported(e, `'${e.text}' is not a local variable or a module constant with a literal value`);
  }

  binary(e: ts.BinaryExpression, st: State, m: Mode): Val {
    const op = this.g.mutation?.node === e ? this.g.mutation.op! : e.operatorToken.kind;
    if (op === K.AmpersandAmpersandToken || op === K.BarBarToken) {
      const isAnd = op === K.AmpersandAmpersandToken;
      const a = this.bool(e.left, st, m);
      const b = this.under(isAnd ? a : `(not ${a})`, st, (s) => this.bool(e.right, s, m));
      return { k: "bool", t: `(${isAnd ? "and" : "or"} ${a} ${b})` };
    }
    if (op === K.EqualsToken || COMPOUND.has(op)) throw new Unsupported(e, "assignment is only supported as a statement");
    return this.arith(op, this.eval(e.left, st, m), this.eval(e.right, st, m), e, st, m);
  }

  /** Strict equality between two values, at one sort. */
  equal(a0: Val, b0: Val, at: ts.Node): string {
    const [a, b] = this.unify(a0, b0, at);
    if (a.k === "record" || a.k === "array" || a.k === "void" || b.k === "record" || b.k === "array" || b.k === "void") {
      throw new Unsupported(at, `'===' on ${showSort(a)} compares identity, which is not modelled; compare fields instead`);
    }
    return `(${a.k === "number" ? "fp.eq" : "="} ${a.t} ${b.t})`;
  }

  arith(op: ts.SyntaxKind, a0: Val, b0: Val, at: ts.Node, st: State, m: Mode): Val {
    const text = ts.tokenToString(op) ?? "operator";
    let [a, b] = this.unify(a0, b0, at);
    if (op === K.SlashToken && a.k === "int" && b.k === "int" && a.lit !== undefined && b.lit !== undefined) {
      a = this.coerce(a, { k: "number" }, at);
      b = this.coerce(b, { k: "number" }, at);
    }
    if (op === K.EqualsEqualsEqualsToken || op === K.ExclamationEqualsEqualsToken) {
      const eq = this.equal(a, b, at);
      return { k: "bool", t: op === K.EqualsEqualsEqualsToken ? eq : `(not ${eq})` };
    }
    if (a.k === "int" && b.k === "int") {
      const x = a.t, y = b.t;
      const ranged = (t: string): Val => {
        if (!m.contract) this.prove("overflow", `stays a safe integer: ${at.getText()}`, at, inRange(t), st);
        return { k: "int", t };
      };
      switch (op) {
        case K.PlusToken: return ranged(`(+ ${x} ${y})`);
        case K.MinusToken: return ranged(`(- ${x} ${y})`);
        case K.AsteriskToken: return ranged(`(* ${x} ${y})`);
        case K.PercentToken:
          this.divisor(y, at, st, m);
          return { k: "int", t: `(js_rem ${x} ${y})` };
        case K.LessThanToken: return { k: "bool", t: `(< ${x} ${y})` };
        case K.LessThanEqualsToken: return { k: "bool", t: `(<= ${x} ${y})` };
        case K.GreaterThanToken: return { k: "bool", t: `(> ${x} ${y})` };
        case K.GreaterThanEqualsToken: return { k: "bool", t: `(>= ${x} ${y})` };
        case K.SlashToken: throw new Unsupported(at, "int / int may be fractional: wrap it in Math.floor, Math.trunc or Math.ceil, or use number");
      }
    }
    if (a.k === "number" && b.k === "number") {
      const x = a.t, y = b.t;
      const round = (f: string): Val => ({ k: "number", t: `(${f} RNE ${x} ${y})` });
      switch (op) {
        case K.PlusToken: return round("fp.add");
        case K.MinusToken: return round("fp.sub");
        case K.AsteriskToken: return round("fp.mul");
        case K.SlashToken: return round("fp.div");
        case K.LessThanToken: return { k: "bool", t: `(fp.lt ${x} ${y})` };
        case K.LessThanEqualsToken: return { k: "bool", t: `(fp.leq ${x} ${y})` };
        case K.GreaterThanToken: return { k: "bool", t: `(fp.gt ${x} ${y})` };
        case K.GreaterThanEqualsToken: return { k: "bool", t: `(fp.geq ${x} ${y})` };
      }
    }
    throw new Unsupported(at, `'${text}' on ${showSort(a)} is not in the verified subset`);
  }

  divisor(y: string, at: ts.Node, st: State, m: Mode): void {
    if (!m.contract) this.prove("divisor", `divisor is not zero: ${at.getText()}`, at, `(not (= ${y} 0))`, st);
  }

  object(e: ts.ObjectLiteralExpression, st: State, m: Mode): Val {
    const fields = new Map<string, Val>();
    e.properties.forEach((p, i) => {
      if (ts.isSpreadAssignment(p)) {
        const v = this.eval(p.expression, st, m);
        if (i !== 0 || v.k !== "record") throw new Unsupported(p, "a spread must be a record and come first");
        for (const [f, x] of Object.entries(v.fields)) fields.set(f, x);
      } else if (ts.isPropertyAssignment(p) && ts.isIdentifier(p.name) && p.name.text !== "__proto__") {
        fields.set(p.name.text, this.eval(p.initializer, st, m));
      } else if (ts.isShorthandPropertyAssignment(p)) {
        const s = this.checker.getShorthandAssignmentValueSymbol(p);
        const v = s && st.env.get(s);
        if (!v) throw new Unsupported(p, `'${p.name.text}' is not a local variable`);
        fields.set(p.name.text, v);
      } else throw new Unsupported(p, "only plain properties are supported in object literals");
    });
    return { k: "record", name: "{…}", fields: Object.fromEntries(fields) };
  }

  call(e: ts.CallExpression, st: State, m: Mode): Val {
    if (e.questionDotToken) throw new Unsupported(e, "optional calls are not supported");
    if (e.arguments.some(ts.isSpreadElement)) throw new Unsupported(e, "spread arguments are not supported");
    const contract = contractName(this.checker, e);
    if (contract) return this.contractCall(contract, e, st, m);
    if (ts.isPropertyAccessExpression(e.expression)) return this.builtin(e, e.expression, st, m);

    const s = resolveSymbol(this.checker, e.expression);
    const callee = s && this.g.p.fns.get(s);
    if (!callee) throw new Unsupported(e, `'${e.expression.getText()}' has no contract; add one, or wrap it in a trusted() function`);
    if (callee.error) throw new Unsupported(e, `'${callee.name}' is not usable: ${callee.error.message}`);
    if (e.arguments.length !== callee.params.length) throw new Unsupported(e, "wrong number of arguments");
    const args = callee.params.map((p, i) => this.coerce(this.eval(e.arguments[i]!, st, m), p.sort, e.arguments[i]!));
    const env = new Map(callee.params.map((p, i) => [p.symbol, args[i]!] as const));
    if (callee !== this.fn) this.out.deps.add(callee);

    if (callee.spec) {
      if (!m.contract) throw new Unsupported(e, `'${callee.name}' is a spec function: only contracts may call it`);
      const flat = args.flatMap((a) => (a.k === "array" ? [a.t, a.len] : [(a as { t: string }).t]));
      let name: string;
      if (this.specSelf?.fn === callee) {
        name = this.specSelf.name;
        if (m.quant) throw new Unsupported(e, "a spec function cannot recurse inside forall or exists");
        this.terminates(callee, env, e, st);
      } else name = this.g.specFor(callee, e).name;
      return { k: callee.ret.k as Scalar, t: flat.length ? `(${name} ${flat.join(" ")})` : name };
    }
    if (m.contract) throw new Unsupported(e, `contracts may only call spec functions, and '${callee.name}' is not one`);

    const cs: State = { ...st, env };
    for (const r of callee.requires) {
      const goal = this.bool(r, cs, CONTRACT);
      this.prove("precondition", `${callee.name} requires ${r.getText()}`, e, goal, { ...st, facts: st.facts });
    }
    if (this.fn.total && !callee.total) throw new Unsupported(e, `a total() function cannot call '${callee.name}', which is not total()`);
    if (this.g.sameGroup(this.fn, callee) && (this.fn.total || this.fn.decreases)) this.terminates(callee, env, e, st);
    const result = this.freshVal(callee.ret, callee.name, st);
    this.assumeEnsures(callee, env, result, st);
    st.summarized = true;
    return result;
  }

  assumeEnsures(callee: Fn, params: Map<ts.Symbol, Val>, result: Val, st: State): void {
    for (const c of callee.ensures) {
      const env = new Map(params);
      const r = c.parameters[0];
      if (r) env.set(this.checker.getSymbolAtLocation(r.name)!, result);
      const s: State = { env, facts: st.facts, summarized: false };
      st.facts.push(this.bool(c.body as ts.Expression, s, CONTRACT));
    }
  }

  /** The callee's measure at these arguments is below ours, and ours is bounded below. */
  terminates(callee: Fn, env: Map<ts.Symbol, Val>, at: ts.Node, st: State): void {
    if (!this.fn.decreases || !callee.decreases) {
      throw new Unsupported(at, `recursion needs decreases(...) in '${(this.fn.decreases ? callee : this.fn).name}'`);
    }
    const mode: Mode = this.fn.spec ? { contract: true, quant: false, specBody: true } : CONTRACT;
    const before = this.entryMeasure ?? this.int(this.fn.decreases, { ...st, env: this.entry }, mode);
    const after = this.int(callee.decreases, { ...st, env }, mode);
    this.prove("decreases", `recursion measure falls: ${callee.decreases.getText()}`, at, `(and (<= 0 ${before}) (< ${after} ${before}))`, st);
  }

  contractCall(name: string, e: ts.CallExpression, st: State, m: Mode): Val {
    if (!m.contract) throw new Unsupported(e, `${name}(...) is not allowed here`);
    if (name === "implies") {
      const a = this.bool(e.arguments[0]!, st, m);
      const b = this.under(a, st, (s) => this.bool(e.arguments[1]!, s, m));
      return { k: "bool", t: `(=> ${a} ${b})` };
    }
    if (name === "forall" || name === "exists") {
      const lo = this.int(e.arguments[0]!, st, m);
      const hi = this.int(e.arguments[1]!, st, m);
      const f = strip(e.arguments[2]!);
      if (!ts.isArrowFunction(f) || ts.isBlock(f.body) || f.parameters.length !== 1) throw new Unsupported(e, `write ${name}(lo, hi, (i) => condition)`);
      const v = this.g.fresh(f.parameters[0]!.name.getText());
      const s = fork(st);
      s.env.set(this.checker.getSymbolAtLocation(f.parameters[0]!.name)!, { k: "int", t: v });
      const body = this.bool(f.body, s, { ...m, quant: true });
      const range = `(and (<= ${lo} ${v}) (< ${v} ${hi}))`;
      return { k: "bool", t: name === "forall" ? `(forall ((${v} Int)) (=> ${range} ${body}))` : `(exists ((${v} Int)) (and ${range} ${body}))` };
    }
    throw new Unsupported(e, `${name}(...) is not allowed here`);
  }

  builtin(e: ts.CallExpression, f: ts.PropertyAccessExpression, st: State, m: Mode): Val {
    const name = this.g.mutation?.node === f ? this.g.mutation.call! : f.name.text;
    const no = (): never => { throw new Unsupported(e, `call to '${f.getText()}' is not in the verified subset`); };
    const isMath = this.isGlobal(f.expression, "Math");
    if (!isMath && !this.isGlobal(f.expression, "Number")) return no();
    const arg = e.arguments[0];
    if (!arg) return no();
    const inner = strip(arg);
    const intDiv = { floor: "js_floordiv", ceil: "js_ceildiv", trunc: "js_truncdiv" }[name];
    if (isMath && intDiv && ts.isBinaryExpression(inner) && inner.operatorToken.kind === K.SlashToken) {
      const a = this.eval(inner.left, st, m), b = this.eval(inner.right, st, m);
      if (a.k === "int" && b.k === "int") {
        // The double quotient of two safe integers never rounds across an integer, so this is exact.
        this.divisor(b.t, inner, st, m);
        return { k: "int", t: `(${intDiv} ${a.t} ${b.t})` };
      }
      const q = this.arith(K.SlashToken, a, b, inner, st, m);
      if (q.k !== "number") return no();
      return { k: "number", t: `(fp.roundToIntegral ${{ floor: "RTN", ceil: "RTP", trunc: "RTZ" }[name]} ${q.t})` };
    }
    const vs = e.arguments.map((a) => this.eval(a, st, m));
    const v = vs[0]!;
    if (isMath && (name === "min" || name === "max")) {
      return vs.slice(1).reduce((a0, b0) => {
        const [a, b] = this.unify(a0, b0, e);
        if (a.k === "int" && b.k === "int") return { k: "int", t: `(ite (${name === "min" ? "<=" : ">="} ${a.t} ${b.t}) ${a.t} ${b.t})` };
        if (a.k === "number" && b.k === "number") return { k: "number", t: `(js_f${name} ${a.t} ${b.t})` };
        return no();
      }, v);
    }
    if (vs.length !== 1) return no();
    if (isMath && name === "abs") {
      if (v.k === "int") return { k: "int", t: `(ite (>= ${v.t} 0) ${v.t} (- ${v.t}))` };
      if (v.k === "number") return { k: "number", t: `(fp.abs ${v.t})` };
    }
    if (isMath && intDiv) {
      if (v.k === "int") return v;
      if (v.k === "number") return { k: "number", t: `(fp.roundToIntegral ${{ floor: "RTN", ceil: "RTP", trunc: "RTZ" }[name]} ${v.t})` };
    }
    if (!isMath && (v.k === "number" || v.k === "int")) {
      const isNum = v.k === "number";
      if (name === "isNaN") return { k: "bool", t: isNum ? `(fp.isNaN ${v.t})` : "false" };
      const finite = isNum ? `(not (or (fp.isNaN ${v.t}) (fp.isInfinite ${v.t})))` : "true";
      if (name === "isFinite") return { k: "bool", t: finite };
      if (name === "isInteger") return { k: "bool", t: isNum ? `(and ${finite} (fp.eq ${v.t} (fp.roundToIntegral RTZ ${v.t})))` : "true" };
    }
    return no();
  }

  // ---- statements ----

  block(stmts: readonly ts.Statement[], st: State): Outcome[] {
    let live: State[] = [st];
    const done: Outcome[] = [];
    for (const s of stmts) {
      const next: State[] = [];
      for (const l of live) for (const o of this.stmt(s, l)) o.how === "next" ? next.push(o.st) : done.push(o);
      live = next;
      if (live.length + done.length > MAX_PATHS) throw new Unsupported(s, `more than ${MAX_PATHS} paths; split the function up`);
      if (live.length === 0) break;
    }
    return [...done, ...live.map((l): Outcome => ({ how: "next", st: l }))];
  }

  stmt(s: ts.Statement, st: State): Outcome[] {
    const next: Outcome[] = [{ how: "next", st }];
    if (ts.isBlock(s)) return this.block(s.statements, st);
    if (ts.isEmptyStatement(s)) return next;
    if (ts.isVariableStatement(s)) { this.declare(s.declarationList, st); return next; }
    if (ts.isExpressionStatement(s)) {
      const c = contractName(this.checker, s.expression);
      if (c === "assert" || c === "assume") {
        const arg = (s.expression as ts.CallExpression).arguments[0]!;
        const goal = this.bool(arg, st, CONTRACT);
        if (c === "assert") this.prove("assert", arg.getText(), arg, goal, st);
        else {
          st.facts.push(goal);
          if (!this.out.assumptions.includes(arg)) this.out.assumptions.push(arg);
        }
        return next;
      }
      if (c === "invariant" || c === "decreases") throw new Unsupported(s, `${c}(...) must come first in ${c === "invariant" ? "a loop" : "a function or loop"} body`);
      if (c) throw new Unsupported(s, `${c}(...) must come first in a function body`);
      this.effect(s.expression, st);
      return next;
    }
    if (ts.isIfStatement(s)) {
      const c = this.bool(s.expression, st, CODE);
      const a = fork(st), b = fork(st);
      a.facts.push(c);
      b.facts.push(`(not ${c})`);
      return [...this.stmt(s.thenStatement, a), ...(s.elseStatement ? this.stmt(s.elseStatement, b) : [{ how: "next", st: b } as Outcome])];
    }
    if (ts.isReturnStatement(s)) {
      const val: Val = s.expression ? this.coerce(this.eval(s.expression, st, CODE), this.fn.ret, s.expression) : { k: "void" };
      if (!s.expression && this.fn.ret.k !== "void") throw new Unsupported(s, "return needs a value");
      return [{ how: "return", st, val, node: s }];
    }
    if (ts.isThrowStatement(s)) { this.prove("throw", "this throw is never reached", s, "false", st); return []; }
    if (ts.isBreakStatement(s) && !s.label) return [{ how: "break", st }];
    if (ts.isContinueStatement(s) && !s.label) return [{ how: "continue", st }];
    if (ts.isWhileStatement(s)) return this.loop(s, s.expression, undefined, st);
    if (ts.isForOfStatement(s)) return this.forOf(s, st);
    if (ts.isSwitchStatement(s)) return this.switchStmt(s, st);
    if (ts.isForStatement(s)) {
      if (s.initializer) {
        if (ts.isVariableDeclarationList(s.initializer)) this.declare(s.initializer, st);
        else this.effect(s.initializer, st);
      }
      return this.loop(s, s.condition, s.incrementor, st);
    }
    throw new Unsupported(s, `${K[s.kind]} is not in the verified subset`);
  }

  declare(list: ts.VariableDeclarationList, st: State): void {
    if (!(list.flags & ts.NodeFlags.BlockScoped)) throw new Unsupported(list, "use let or const instead of var");
    for (const d of list.declarations) {
      if (!ts.isIdentifier(d.name)) throw new Unsupported(d, "destructuring is not supported");
      if (!d.initializer) throw new Unsupported(d, "variables need an initial value");
      const v = this.eval(d.initializer, st, CODE);
      const val = d.type ? this.coerce(v, sortOf(this.checker, d.type), d) : v;
      st.env.set(this.checker.getSymbolAtLocation(d.name)!, val);
    }
  }

  /** Assignments, ++/-- and calls made for their contract. */
  effect(e0: ts.Expression, st: State): void {
    const e = strip(e0);
    if (ts.isCallExpression(e)) { this.eval(e, st, CODE); return; }
    if ((ts.isPostfixUnaryExpression(e) || ts.isPrefixUnaryExpression(e)) && (e.operator === K.PlusPlusToken || e.operator === K.MinusMinusToken)) {
      const op = e.operator === K.PlusPlusToken ? K.PlusToken : K.MinusToken;
      const old = this.eval(e.operand, st, CODE);
      this.assign(e.operand, this.arith(op, old, { k: "int", t: "1", lit: 1 }, e, st, CODE), st);
      return;
    }
    if (ts.isBinaryExpression(e)) {
      const op = e.operatorToken.kind;
      if (op === K.EqualsToken) return this.assign(e.left, this.eval(e.right, st, CODE), st);
      const base = COMPOUND.get(op);
      if (base) {
        const old = this.eval(e.left, st, CODE);
        return this.assign(e.left, this.arith(this.g.mutation?.node === e ? this.g.mutation.op! : base, old, this.eval(e.right, st, CODE), e, st, CODE), st);
      }
    }
    throw new Unsupported(e, "this expression has no supported effect");
  }

  assign(target: ts.Expression, v: Val, st: State): void {
    const t = strip(target);
    if (!ts.isIdentifier(t)) throw new Unsupported(t, "mutating objects and arrays is not supported: aliasing is not modelled. Build a new value instead");
    const s = resolveSymbol(this.checker, t)!;
    const old = st.env.get(s);
    if (!old) throw new Unsupported(t, `'${t.text}' is not a local variable`);
    // A `let` that began as an integer literal is an int; it keeps that sort.
    st.env.set(s, this.coerce(v, this.sortOfVal(old), t));
  }

  loop(s: ts.WhileStatement | ts.ForStatement, cond: ts.Expression | undefined, inc: ts.Expression | undefined, st: State): Outcome[] {
    const stmts = ts.isBlock(s.statement) ? [...s.statement.statements] : [s.statement];
    const invariants: ts.Expression[] = [];
    let measure: ts.Expression | undefined;
    while (stmts[0] && ts.isExpressionStatement(stmts[0])) {
      const c = contractName(this.checker, stmts[0].expression);
      if (c !== "invariant" && c !== "decreases") break;
      const arg = (stmts[0].expression as ts.CallExpression).arguments[0]!;
      if (c === "invariant") invariants.push(arg);
      else if (measure) throw new Unsupported(arg, "only one decreases clause is allowed");
      else measure = arg;
      stmts.shift();
    }
    if (this.fn.total && !measure) throw new Unsupported(s, "a loop in a total() function needs decreases(...)");

    for (const i of invariants) this.prove("invariant", `holds on entry: ${i.getText()}`, i, this.bool(i, st, CONTRACT), st);

    // Forget everything the loop may change, then keep only what the invariants say.
    const nodes: ts.Node[] = [s.statement];
    if (cond) nodes.push(cond);
    if (inc) nodes.push(inc);
    const changed = this.assignedIn(nodes);
    const head = fork(st);
    head.summarized = true;
    for (const [sym, v] of st.env) if (changed.has(sym)) head.env.set(sym, this.freshVal(this.sortOfVal(v), sym.name, head));
    for (const i of invariants) head.facts.push(this.bool(i, head, CONTRACT));

    const c = cond ? this.bool(cond, head, CODE) : "true";
    const exit = fork(head);
    exit.facts.push(`(not ${c})`);
    const body = fork(head);
    body.facts.push(c);
    const before = measure && this.int(measure, body, CONTRACT);

    const out: Outcome[] = cond ? [{ how: "next", st: exit }] : [];
    for (const o of this.block(stmts, body)) {
      if (o.how === "return") out.push(o);
      else if (o.how === "break") out.push({ how: "next", st: o.st });
      else {
        if (inc) this.effect(inc, o.st);
        for (const i of invariants) this.prove("invariant", `kept by each iteration: ${i.getText()}`, i, this.bool(i, o.st, CONTRACT), o.st);
        if (measure) {
          const after = this.int(measure, o.st, CONTRACT);
          this.prove("decreases", `loop measure falls: ${measure.getText()}`, measure, `(and (<= 0 ${before}) (< ${after} ${before}))`, o.st);
        }
      }
    }
    return out;
  }

  /** Local variables that these nodes may assign to. */
  assignedIn(nodes: ts.Node[]): Set<ts.Symbol> {
    const out = new Set<ts.Symbol>();
    const visit = (n: ts.Node): void => {
      let t: ts.Expression | undefined;
      if (ts.isPostfixUnaryExpression(n) || ts.isPrefixUnaryExpression(n)) t = n.operand;
      else if (ts.isBinaryExpression(n) && n.operatorToken.kind >= K.FirstAssignment && n.operatorToken.kind <= K.LastAssignment) t = n.left;
      if (t && ts.isIdentifier(strip(t))) out.add(resolveSymbol(this.checker, strip(t))!);
      ts.forEachChild(n, visit);
    };
    for (const n of nodes) visit(n);
    return out;
  }

  /**
   * `for (const x of xs)` walks the elements of an array.
   * `for (const [i, x] of xs.entries())` also names the position, so invariants and decreases can use `i`.
   */
  forOf(s: ts.ForOfStatement, st: State): Outcome[] {
    if (s.awaitModifier) throw new Unsupported(s, "for await is not supported");
    const init = s.initializer;
    if (!ts.isVariableDeclarationList(init) || !(init.flags & ts.NodeFlags.BlockScoped)) {
      throw new Unsupported(s.initializer, "for...of needs const or let: for (const x of xs)");
    }
    if (init.declarations.length !== 1) throw new Unsupported(s.initializer, "for...of takes one variable");
    const decl = init.declarations[0]!;
    if (decl.initializer) throw new Unsupported(decl, "the loop variable of for...of has no initial value");

    const ex = strip(s.expression);
    let isEntries = false;
    let iterable: ts.Expression = s.expression;
    if (ts.isCallExpression(ex) && ts.isPropertyAccessExpression(ex.expression)
      && ex.expression.name.text === "entries" && ex.arguments.length === 0) {
      isEntries = true;
      iterable = ex.expression.expression;
    }
    const arr = this.eval(iterable, st, CODE);
    if (arr.k !== "array") throw new Unsupported(s.expression, `for...of only supports arrays, found ${showSort(arr)}`);

    let idxSym: ts.Symbol | undefined;
    let elemSym: ts.Symbol;
    if (ts.isArrayBindingPattern(decl.name)) {
      if (!isEntries) {
        throw new Unsupported(decl.name, "destructuring in for...of is only supported with xs.entries(): for (const [i, x] of xs.entries())");
      }
      const els = decl.name.elements;
      const [iEl, xEl] = els;
      if (els.length !== 2 || !iEl || !xEl || !ts.isBindingElement(iEl) || !ts.isBindingElement(xEl)
        || !ts.isIdentifier(iEl.name) || !ts.isIdentifier(xEl.name)
        || iEl.dotDotDotToken || xEl.dotDotDotToken || iEl.initializer || xEl.initializer) {
        throw new Unsupported(decl.name, "write for (const [i, x] of xs.entries())");
      }
      idxSym = this.checker.getSymbolAtLocation(iEl.name)!;
      elemSym = this.checker.getSymbolAtLocation(xEl.name)!;
    } else if (ts.isIdentifier(decl.name)) {
      if (isEntries) throw new Unsupported(decl.name, "xs.entries() gives [index, element]; write for (const [i, x] of xs.entries())");
      elemSym = this.checker.getSymbolAtLocation(decl.name)!;
    } else {
      throw new Unsupported(decl.name, "the loop variable of for...of must be a plain name");
    }

    const stmts = ts.isBlock(s.statement) ? [...s.statement.statements] : [s.statement];
    const invariants: ts.Expression[] = [];
    let measure: ts.Expression | undefined;
    while (stmts[0] && ts.isExpressionStatement(stmts[0])) {
      const c = contractName(this.checker, stmts[0].expression);
      if (c !== "invariant" && c !== "decreases") break;
      const arg = (stmts[0].expression as ts.CallExpression).arguments[0]!;
      if (c === "invariant") invariants.push(arg);
      else if (measure) throw new Unsupported(arg, "only one decreases clause is allowed");
      else measure = arg;
      stmts.shift();
    }
    if (this.fn.total && !measure) throw new Unsupported(s, "a loop in a total() function needs decreases(...)");

    const { t, len, elem } = arr;
    const bind = (to: State, idx: string): void => {
      if (idxSym) to.env.set(idxSym, { k: "int", t: idx });
      const at = `(select ${t} ${idx})`;
      to.env.set(elemSym, { k: elem, t: at });
      if (elem === "int") to.facts.push(inRange(at));
    };

    const entry = fork(st);
    bind(entry, "0");
    for (const i of invariants) this.prove("invariant", `holds on entry: ${i.getText()}`, i, this.bool(i, entry, CONTRACT), entry);

    const changed = this.assignedIn([s.statement]);
    const head = fork(st);
    head.summarized = true;
    for (const [sym, v] of st.env) {
      if (changed.has(sym) && sym !== elemSym && sym !== idxSym) head.env.set(sym, this.freshVal(this.sortOfVal(v), sym.name, head));
    }
    const idx = this.g.fresh("i");
    this.out.decls.set(idx, "Int");
    head.facts.push(inRange(idx));
    head.facts.push(`(<= 0 ${idx})`);
    head.facts.push(`(<= ${idx} ${len})`);
    bind(head, idx);
    for (const i of invariants) head.facts.push(this.bool(i, head, CONTRACT));

    const exit = fork(head);
    exit.facts.push(`(not (< ${idx} ${len}))`);
    const body = fork(head);
    body.facts.push(`(< ${idx} ${len})`);
    const before = measure && this.int(measure, body, CONTRACT);

    const out: Outcome[] = [{ how: "next", st: exit }];
    for (const o of this.block(stmts, body)) {
      if (o.how === "return") { out.push(o); continue; }
      if (o.how === "break") { out.push({ how: "next", st: o.st }); continue; }
      // "next" or "continue": the next pass sees the following position.
      const after = fork(o.st);
      bind(after, `(+ ${idx} 1)`);
      for (const i of invariants) this.prove("invariant", `kept by each iteration: ${i.getText()}`, i, this.bool(i, after, CONTRACT), after);
      if (measure) {
        const next = this.int(measure, after, CONTRACT);
        this.prove("decreases", `loop measure falls: ${measure.getText()}`, measure, `(and (<= 0 ${before}) (< ${next} ${before}))`, after);
      }
    }
    return out;
  }

  /** `switch` compares the discriminant with each case in turn and falls through until a break. */
  switchStmt(s: ts.SwitchStatement, st: State): Outcome[] {
    const disc = this.eval(s.expression, st, CODE);
    const clauses = [...s.caseBlock.clauses];
    const out: Outcome[] = [];
    const run = (from: number, entry: State): void => {
      let live: State[] = [entry];
      const broken: State[] = [];
      for (let j = from; j < clauses.length && live.length > 0; j++) {
        const next: State[] = [];
        for (const l of live) {
          for (const o of this.block(clauses[j]!.statements, l)) {
            if (o.how === "next") next.push(o.st); // fall through to the next clause
            else if (o.how === "break") broken.push(o.st); // leave the switch
            else out.push(o); // return or continue passes through
          }
        }
        live = next;
      }
      for (const l of [...broken, ...live]) out.push({ how: "next", st: l });
    };
    const fails: string[] = [];
    let defaultIndex = -1;
    for (let i = 0; i < clauses.length; i++) {
      const c = clauses[i]!;
      if (ts.isDefaultClause(c)) { defaultIndex = i; continue; }
      const probe = fork(st);
      for (const f of fails) probe.facts.push(f);
      const eq = this.equal(disc, this.eval(c.expression, probe, CODE), c.expression);
      const entry = fork(st);
      entry.facts.push(and([...fails, eq]));
      run(i, entry);
      fails.push(`(not ${eq})`);
    }
    if (defaultIndex >= 0) {
      const entry = fork(st);
      entry.facts.push(and(fails));
      run(defaultIndex, entry);
    } else if (fails.length) {
      const exit = fork(st);
      exit.facts.push(and(fails));
      out.push({ how: "next", st: exit });
    } else {
      out.push({ how: "next", st });
    }
    return out;
  }
}
