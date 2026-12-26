// Turns a tsproof JSON report into what the editor shows. No editor API here, so it can be tested alone.

const LABELS = { verified: "✓ proved", conditional: "~ proved, but relies on something unproved", failed: "✗ not proved", unsupported: "✗ not supported", trusted: "! trusted, not checked" };

/** @returns {{ problems: Map<string, object[]>, lenses: Map<string, object[]> }} */
const fromReport = (report) => {
  const problems = new Map(), lenses = new Map();
  const add = (map, file, item) => { if (file) map.set(file, [...(map.get(file) ?? []), item]); };
  const at = (x) => ({ line: Math.max(0, (x.line ?? 1) - 1), column: Math.max(0, (x.column ?? 1) - 1) });
  for (const e of report.errors) add(problems, e.file, { ...at(e), severity: "error", message: e.message, code: "error" });
  for (const f of report.functions) {
    const proved = f.goals.filter((g) => g.status === "proved").length;
    add(lenses, f.file, { ...at(f), title: f.status === "failed" ? `${LABELS.failed} (${proved} of ${f.goals.length} goals)` : LABELS[f.status] });
    if (f.error) add(problems, f.error.file, { ...at(f.error), severity: "error", message: f.error.message, code: "unsupported" });
    if (f.status === "conditional") add(problems, f.file, { ...at(f), severity: "warning", message: `${f.name} relies on unverified: ${f.reliesOn.join(", ")}`, code: "conditional" });
    for (const a of f.assumptions) add(problems, a.file, { ...at(a), severity: "information", message: `Assumed without proof: ${a.text}`, code: "assume" });
    for (const g of f.goals) {
      if (g.status === "proved") continue;
      const values = (g.counterexample ?? []).map((c) => `${c.label} = ${c.value}`).join(", ");
      const lines = [
        `Not proved: ${g.message}`,
        g.detail && `The ${g.detail}.`,
        values && `${g.concrete ? "Fails for" : "May fail for"} ${values}`,
        g.hint,
      ];
      add(problems, g.file, { ...at(g), severity: "error", message: lines.filter(Boolean).join("\n"), code: g.kind });
    }
  }
  return { problems, lenses };
};

module.exports = { fromReport };
