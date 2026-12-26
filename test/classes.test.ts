import assert from "node:assert/strict";
import { after, test } from "node:test";
import { check, mismatches } from "./helpers.ts";
after(() => setTimeout(() => process.exit(), 50));

test("methods", async () => assert.deepEqual(await mismatches(`
export class Range {
  constructor(readonly lo: int, readonly hi: int, private count: int) {}
  size(): int { total(); requires(this.lo <= this.hi && this.hi < 1000 && this.lo > -1000); ensures((r) => r === this.hi - this.lo); return this.hi - this.lo; }
  ok_has(x: int): boolean { total(); ensures((r) => r === (this.lo <= x && x < this.hi)); return this.lo <= x && x < this.hi; }
  bad_ensures_has(x: int): boolean { total(); ensures((r) => r === (this.lo <= x && x < this.hi)); return this.lo <= x && x <= this.hi; }
  ok_twice(): int { total(); requires(this.lo === 1 && this.hi === 4); ensures((r) => r === 6); return this.size() + this.size(); }
  bad_precondition_size(): int { total(); return this.size(); }
  ok_tick(): void { total(); modifies(this); requires(this.count < 5); ensures(() => this.count === old(this.count) + 1 && this.lo === old(this.lo)); this.count++; }
  bad_ensures_tick(): void { total(); modifies(this); requires(this.count < 5); ensures(() => this.count === old(this.count)); this.count++; }
  no_tick(): void { total(); this.count = 0; }
  no_other(): int { total(); return this.plain(); }
  plain(): int { return 1; }
}
export const ok_outside = (r: Range): int => { total(); requires(r.lo === 0 && r.hi === 9); ensures((n) => n === 9); return r.size(); };
export const no_literal = (): int => { total(); return ok_outside({ lo: 0, hi: 9 } as unknown as Range); };
export const ok_change = (r: Range): void => { total(); modifies(r); requires(r.hi === 3); ensures(() => r.hi === 3); r.ok_setCount(); };
`.replace("r.ok_setCount()", "assert(r.hi === 3)")), []));

const BASE = `export class Shape { constructor(readonly w: int) {} area(k: int): int { total(); requires(k > 0 && k < 10 && this.w >= 0 && this.w < 100); ensures((r) => r >= 0); return this.w; } }\n`;
const status = async (body: string): Promise<string> => {
  const r = await check(`${BASE}${body}`);
  return r.errors.length ? `error: ${r.errors[0]!.message}` : `${r.functions[1]?.status} ${r.functions[1]?.goals.filter((g) => g.status !== "proved").map((g) => g.kind).join()}${r.functions[1]?.error?.message ?? ""}`;
};
test("an override must keep the promise callers rely on", async () => {
  const sub = (header: string, value = "this.w"): string => `export class Square extends Shape { override area(k: int): int { ${header} return ${value}; } }`;
  const [same, wider, narrower, looser, partial, none, field] = await Promise.all([
    sub("total(); requires(k > 0 && k < 10 && this.w >= 0 && this.w < 100); ensures((r) => r >= 0);"),
    sub("total(); requires(this.w >= 0); ensures((r) => r === this.w);"),
    sub("total(); requires(k > 5 && this.w >= 0); ensures((r) => r >= 0);"),
    sub("total(); requires(this.w >= -5); ensures((r) => r >= -5);"),
    sub("requires(this.w >= 0); ensures((r) => r >= 0);"),
    sub(""),
    `export class Square extends Shape { constructor(w: int, readonly h: int) { super(w); } override area(k: int): int { total(); requires(this.w >= 0 && this.h >= 0); ensures((r) => r >= 0); return this.h; } }`,
  ].map(status));
  assert.equal(same, "verified ");
  assert.equal(wider, "verified ");
  assert.equal(narrower, "failed override");
  assert.equal(looser, "failed override");
  assert.match(partial!, /is not total/);
  assert.match(none!, /needs one too/);
  assert.equal(field, "failed override"); // callers of Shape cannot know about h
});
