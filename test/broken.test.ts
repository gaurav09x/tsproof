import assert from "node:assert/strict";
import path from "node:path";
import { after, test } from "node:test";
import { verify } from "../dist/api.js";
after(() => setTimeout(() => process.exit(), 50));

const root = path.join(import.meta.dirname, "..");
test("every broken example fails for a stated reason", async () => {
  // Decimal rounding is slow to solve on a busy machine, and this is not about speed.
  const r = await verify([path.join(root, "examples/broken")], { timeout: 60_000 });
  assert.deepEqual(r.functions.map((f) => f.status), Array(6).fill("failed"));
  assert.ok(r.functions.every((f) => f.goals.some((g) => g.counterexample?.length)));
});
