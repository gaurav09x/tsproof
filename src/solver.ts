import type { FnGoals, Obligation, SpecDef } from "./vcgen.ts";
import { PRELUDE, type Val, and } from "./values.ts";
import { evaluate, loadZ3 } from "./z3.ts";

export interface Answer { status: "proved" | "failed" | "unknown"; detail?: string; model?: { label: string; value: string }[] }
const PREVIEW = 8;

const mentions = (text: string): Set<string> => new Set(text.match(/[A-Za-z0-9_]+![0-9]+(?:_len)?/g) ?? []);

/** Self-contained SMT-LIB script. Only definitions the goal can reach are included. */
export const script = (goals: FnGoals, asserts: string[], specs: Iterable<SpecDef>, timeout: number): string => {
  const all = [...specs];
  const need = mentions(asserts.join(" "));
  for (const s of [...all].reverse()) {
    if (need.has(s.name) && s.fn !== goals.fn) for (const n of mentions(s.define)) need.add(n);
  }
  const defs = all.filter((s) => need.has(s.name))
    // While proving that a spec function terminates, nothing about its value may be assumed.
    .map((s) => (s.fn === goals.fn ? s.declare : s.define));
  const decls = [...goals.decls].filter(([n]) => need.has(n)).map(([n, s]) => `(declare-const ${n} ${s})`);
  return [`(set-option :timeout ${timeout})`, PRELUDE.trim(), ...defs, ...decls, ...asserts.map((a) => `(assert ${a})`), "(check-sat)"].join("\n");
};

export const solve = async (goals: FnGoals, o: Obligation, specs: Iterable<SpecDef>, timeout: number): Promise<Answer & { smt: string }> => {
  const terms: { label: string; val: Val }[] = [];
  const flatten = (label: string, val: Val): void => {
    if (val.k === "record") for (const [f, v] of Object.entries(val.fields)) flatten(`${label}.${f}`, v);
    else if (val.k !== "void") terms.push({ label, val });
  };
  for (const s of o.show) flatten(s.label, s.val);
  // Pin shown terms to names so that every symbol they use is declared.
  const asks = terms.flatMap(({ val }) =>
    val.k === "array" ? [val.len, ...Array.from({ length: PREVIEW }, (_, i) => `(select ${val.t} ${i})`)] : [(val as { t: string }).t]);
  const smt = script(goals, [...o.facts, `(not ${o.goal})`, ...asks.map((a) => `(= ${a} ${a})`)], specs, timeout);
  const { result, values } = await run(smt, asks);
  if (result === "unsat") return { status: "proved", smt };
  if (result !== "sat") return { status: "unknown", detail: result, smt };
  let i = 0;
  const model = terms.map(({ label, val }) => {
    if (val.k !== "array") return { label, value: values[i++] ?? "?" };
    const len = Number(values[i++]);
    const items = values.slice(i, i + PREVIEW).slice(0, len);
    i += PREVIEW;
    return { label, value: `[${items.join(", ")}${len > PREVIEW ? `, … ${len} items` : ""}]` };
  });
  return { status: "failed", model, smt };
};

export const satisfiable = async (goals: FnGoals, facts: string[], specs: Iterable<SpecDef>, timeout: number): Promise<boolean | undefined> => {
  const { result } = await run(script(goals, [and(facts)], specs, timeout), []);
  return result === "sat" ? true : result === "unsat" ? false : undefined;
};

const run = async (smt: string, asks: string[]): Promise<{ result: string; values: string[] }> => {
  const z3 = (await loadZ3()).Z3;
  const cfg = z3.mk_config();
  const ctx = z3.mk_context(cfg);
  z3.del_config(cfg);
  try {
    const answer = (await evaluate(ctx, smt)).trim();
    // Anything but a clean verdict is an internal fault and must never read as a proof.
    if (answer.includes("(error")) throw new Error(`Z3 rejected a generated goal: ${answer}\n${smt}`);
    if (answer === "unknown") {
      const why = (await evaluate(ctx, "(get-info :reason-unknown)")).match(/"(.*)"/)?.[1] ?? "";
      return { result: /timeout|canceled/.test(why) ? "solver timed out" : `solver gave up${why ? `: ${why}` : ""}`, values: [] };
    }
    if (answer !== "sat" && answer !== "unsat") throw new Error(`unexpected Z3 answer: ${answer}`);
    if (answer === "unsat" || asks.length === 0) return { result: answer, values: [] };
    const raw = await evaluate(ctx, `(get-value (${asks.join(" ")}))`);
    if (raw.includes("(error")) return { result: answer, values: [] };
    const parsed = parse(raw) as Sexp[];
    return { result: answer, values: parsed.map((p) => show((p as Sexp[])[1]!)) };
  } finally {
    z3.del_context(ctx);
  }
};

type Sexp = string | Sexp[];
const parse = (text: string): Sexp => {
  const stack: Sexp[][] = [[]];
  for (const tok of text.match(/[()]|[^\s()]+/g) ?? []) {
    if (tok === "(") stack.push([]);
    else if (tok === ")") { const x = stack.pop()!; stack.at(-1)!.push(x); }
    else stack.at(-1)!.push(tok);
  }
  return stack[0]![0]!;
};

const show = (s: Sexp): string => {
  if (typeof s === "string") return s;
  if (s[0] === "-") return `-${show(s[1]!)}`;
  if (s[0] === "_") return ({ NaN: "NaN", "+oo": "Infinity", "-oo": "-Infinity", "+zero": "0", "-zero": "-0" } as Record<string, string>)[s[1] as string] ?? "?";
  if (s[0] === "fp") {
    const bits = s.slice(1).map((b) => {
      const x = b as string;
      return x[1] === "b" ? x.slice(2) : [...x.slice(2)].map((h) => parseInt(h, 16).toString(2).padStart(4, "0")).join("");
    }).join("");
    const view = new DataView(new ArrayBuffer(8));
    view.setBigUint64(0, BigInt(`0b${bits}`));
    const n = view.getFloat64(0);
    return Object.is(n, -0) ? "-0" : String(n);
  }
  return "?";
};
