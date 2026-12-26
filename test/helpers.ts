import fs from "node:fs";
import path from "node:path";
import { type FunctionReport, type Report, verify } from "../dist/api.js";

const TMP = path.join(import.meta.dirname, ".tmp");
let n = 0;
/** Files live inside the package so that `import "tsproof"` resolves to this build. */
export const check = async (source: string, timeout = 5000): Promise<Report> => {
  const dir = path.join(TMP, `${process.pid}-${n++}`);
  fs.mkdirSync(dir, { recursive: true });
  const file = path.join(dir, "input.ts");
  fs.writeFileSync(file, `import * as T from "tsproof";\nimport { assert, assume, decreases, ensures, exists, forall, implies, index, type int, invariant, requires, spec, total, trusted } from "tsproof";\n${source}`);
  try {
    return await verify([file], { timeout });
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
};
export const fn = (r: Report, name: string): FunctionReport => {
  const f = r.functions.find((x) => x.name === name);
  if (!f) throw new Error(`no report for ${name}: ${JSON.stringify(r.errors)}`);
  return f;
};
