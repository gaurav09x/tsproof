import { type Location, type Report, checkFunction, locate, verifiedSources } from "./api.ts";
import { solve } from "./solver.ts";
import { Generator, mutations } from "./vcgen.ts";
import { Unsupported } from "./values.ts";

export interface Survivor extends Location {
  source: string;
  from: string;
  to: string;
  /** True when the solver found an input where the changed body returns something else. */
  certain: boolean;
  example?: { label: string; value: string }[];
}
export interface AuditReport extends Location { name: string; tried: number; caught: number; equivalent: number; survivors: Survivor[] }

/**
 * Mutation testing for contracts. A proof says the body meets the contract; it does not say the
 * contract is worth meeting. If a changed body still verifies and returns something different,
 * the contract does not pin the behaviour down.
 */
export const audit = async (report: Report, timeout: number): Promise<AuditReport[]> => {
  const project = verifiedSources.get(report);
  if (!project || !report.ok) throw new Error("audit needs a passing report from verify()");
  const gen = new Generator(project);
  const out: AuditReport[] = [];
  for (const fn of project.fns.values()) {
    if (fn.spec || fn.trusted || fn.library) continue;
    const r: AuditReport = { ...locate(fn.node), name: fn.name, tried: 0, caught: 0, equivalent: 0, survivors: [] };
    out.push(r);
    for (const m of mutations(project, fn)) {
      r.tried++;
      gen.mutation = m;
      let goals;
      try { goals = gen.goals(fn); } finally { gen.mutation = undefined; }
      const verdict = await checkFunction(goals, gen, timeout, undefined, true);
      if (verdict.status !== "verified") { r.caught++; continue; }
      const survivor: Survivor = { ...locate(m.node), source: m.node.getText().replace(/\s+/g, " "), from: m.from, to: m.to, certain: false };
      let harmless = false;
      try {
        const same = gen.sameResult(fn, m);
        harmless = same !== undefined;
        for (const o of same?.obligations ?? []) {
          const a = await solve(same!, o, gen.specs.values(), timeout);
          if (a.status === "proved") continue;
          harmless = false;
          if (a.status === "failed") {
            survivor.certain = true;
            survivor.example = a.model;
            break;
          }
        }
      } catch (e) {
        if (!(e instanceof Unsupported)) throw e;
        harmless = false;
      }
      if (harmless) r.equivalent++;
      else r.survivors.push(survivor);
    }
  }
  return out;
};
