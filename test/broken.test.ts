import assert from "node:assert/strict";
import path from "node:path";
import { after, test } from "node:test";
import { verify } from "../dist/api.js";
after(() => setTimeout(() => process.exit(), 50));

const root = path.join(import.meta.dirname, "..");
test("every broken example fails for a stated reason", async () => {
  const r = await verify([path.join(root, "examples/broken")]);
  assert.deepEqual(r.functions.map((f) => f.status), Array(6).fill("failed"));
  assert.ok(r.functions.every((f) => f.goals.some((g) => g.counterexample?.length)));
});
