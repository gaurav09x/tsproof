import assert from "node:assert/strict";
import { after, test } from "node:test";
import { evaluate, loadZ3 } from "../dist/z3.js";
after(() => setTimeout(() => process.exit(), 50));

test("a goal reaches the solver unchanged while other calls reuse the stack", async () => {
  const { Z3 } = await loadZ3();
  const goal = `(declare-const alpha!1 Int)${"(assert (> alpha!1 7))".repeat(400)}(assert (< alpha!1 7))(check-sat)`;
  for (let i = 0; i < 60; i++) {
    const ctx = Z3.mk_context(Z3.mk_config());
    const answer = evaluate(ctx, goal);
    const other = Z3.mk_context(Z3.mk_config());
    // Passing a long string overwrites the stack area an unsafe call would still be reading.
    for (let k = 0; k < 20; k++) Z3.mk_string_symbol(other, "#".repeat(12_000));
    assert.equal((await answer).trim(), "unsat");
    Z3.del_context(ctx);
    Z3.del_context(other);
  }
});
