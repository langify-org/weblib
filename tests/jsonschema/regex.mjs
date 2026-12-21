// Supply external operations only. The test process receives no expected answers.
import { createInterface } from "node:readline";

for await (const line of createInterface({ input: process.stdin })) {
  const [schema, instances, resources] = JSON.parse(line);
  const subjects = new Set();
  const patterns = new Set();
  function visit(x, source) {
    if (typeof x === "string" && !source) subjects.add(x);
    if (!x || typeof x !== "object") return;
    for (const [key, value] of Object.entries(x)) {
      if (!source) subjects.add(key);
      if (source && key === "pattern" && typeof value === "string") patterns.add(value);
      if (source && key === "patternProperties") {
        for (const pattern of Object.keys(value)) patterns.add(pattern);
      }
      visit(value, source);
    }
  }
  visit(schema, true);
  for (const doc of Object.values(resources)) visit(doc, true);
  visit(instances, false);
  const matches = [];
  for (const pattern of patterns) {
    const re = new RegExp(pattern, "u");
    for (const text of subjects) if (re.test(text)) matches.push([pattern, text]);
  }
  console.log(JSON.stringify(matches));
}
