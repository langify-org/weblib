// Only called after the peer comparison succeeds. Count generated inputs
// exercising each observation, never the fixed boundary examples.
import { appendFileSync } from "node:fs";

export function observations(suite, inputs, ...groups) {
  const file = process.env.WEBLIB_OBSERVATIONS;
  if (!file) return;
  const peers = groups.map(({predicates, ...source}) => {
    const hits = Object.fromEntries(Object.entries(predicates).map(([key, predicate]) =>
      [key, inputs.filter(predicate).length]));
    return {...source, hits};
  });
  appendFileSync(file, JSON.stringify({
    suite, node: process.version, samples: inputs.length, peers
  }) + "\n");
}
