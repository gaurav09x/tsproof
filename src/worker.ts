// A solver process. Each one answers a single question at a time.
import { type Query, ask } from "./query.ts";

process.on("message", (m: { id: number; query: Query }) => {
  ask(m.query).then(
    (raw) => process.send!({ id: m.id, raw }),
    (e: unknown) => process.send!({ id: m.id, error: e instanceof Error ? e.message : String(e) }),
  );
});
process.on("disconnect", () => process.exit());
