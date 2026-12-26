import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { after, test } from "node:test";
import { check, fn } from "./helpers.ts";
after(() => setTimeout(() => process.exit(), 50));

const root = path.join(import.meta.dirname, "..");
const cli = (...args: string[]) => spawnSync(process.execPath, ["dist/cli.js", ...args], { cwd: root, encoding: "utf8" });

test("a verified build emits plain JavaScript that behaves as proved", () => {
  const out = fs.mkdtempSync(path.join(os.tmpdir(), "tsproof-"));
  try {
    const r = cli("build", "examples/verified", "--out", out);
    assert.equal(r.status, 0, r.stdout + r.stderr);
    fs.writeFileSync(path.join(out, "package.json"), `{"type":"module"}`);
    const js = fs.readFileSync(path.join(out, "numbers.js"), "utf8");
    assert.doesNotMatch(js, /tsproof|ensures|requires|invariant|total\(/);
    execFileSync(process.execPath, ["--input-type=module", "-e", `
      import assert from "node:assert/strict";
      const n = await import(${JSON.stringify(path.join(out, "numbers.js"))});
      const s = await import(${JSON.stringify(path.join(out, "search.js"))});
      const a = await import(${JSON.stringify(path.join(out, "account.js"))});
      const e = await import(${JSON.stringify(path.join(out, "everyday.js"))});
      for (let m = 1; m <= 12; m++) for (const leap of [true, false]) assert.equal(e.daysInMonth(m, leap), new Date(leap ? 2024 : 2023, m, 0).getDate());
      assert.equal(n.factorial(18), 6402373705728000);
      assert.equal(n.sum(1000), 499500);
      assert.equal(n.clamp(11, 0, 10), 10);
      for (let k = 0; k < 500; k++) {
        const xs = Array.from({ length: 1 + k % 20 }, () => Math.floor(Math.random() * 40)).sort((x, y) => x - y);
        const t = k % 40, i = s.binarySearch(xs, t);
        assert.equal(i === -1, !xs.includes(t));
        if (i !== -1) assert.equal(xs[i], t);
        assert.equal(e.contains(xs, t), xs.includes(t));
        assert.equal(e.smallest(xs), Math.min(...xs));
        assert.equal(s.largest(xs), Math.max(...xs));
      }
      assert.deepEqual(a.transfer({ id: 1, balance: 10 }, { id: 2, balance: 5 }, 4), { from: { id: 1, balance: 6 }, to: { id: 2, balance: 9 } });
    `]);
  } finally {
    fs.rmSync(out, { recursive: true, force: true });
  }
});

test("a failed build writes nothing", () => {
  const out = path.join(os.tmpdir(), `tsproof-none-${process.pid}`);
  assert.equal(cli("build", "examples/broken", "--out", out).status, 1);
  assert.equal(fs.existsSync(out), false);
});

test("exit codes and JSON", () => {
  assert.equal(cli("check").status, 2);
  assert.equal(cli("check", "no/such/path").status, 2);
  const r = cli("check", "examples/verified/account.ts", "--json");
  assert.equal(r.status, 0);
  assert.equal(JSON.parse(r.stdout).ok, true);
});

test("assumptions and trusted functions are reported", async () => {
  const r = await check(`function now(): int { trusted(); ensures((r) => r >= 0); return Date.now(); }
export function f(a: int): int { ensures((r) => r >= 0); assume(a >= 0); return Math.max(a, now()); }`);
  assert.equal(r.ok, true);
  assert.equal(fn(r, "now").status, "trusted");
  assert.deepEqual(fn(r, "f").assumptions.map((a) => a.text), ["a >= 0"]);
});
