// Only called after the peer comparison succeeds. Count generated inputs
// exercising each observation, never the fixed boundary examples.
import { appendFileSync } from "node:fs";

export function observations(suite, inputs, predicates, peer) {
  const file = process.env.WEBLIB_OBSERVATIONS;
  if (!file) return;
  const hits = Object.fromEntries(Object.entries(predicates).map(([key, predicate]) =>
    [key, inputs.filter(predicate).length]));
  appendFileSync(file, JSON.stringify({
    suite, peer, node: process.version, samples: inputs.length, hits
  }) + "\n");
}
