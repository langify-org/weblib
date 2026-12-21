// Supply external operations only. The test process receives no expected answers.
import { createInterface } from "node:readline";

for await (const line of createInterface({ input: process.stdin })) {
  const [schema, instances, resources] = JSON.parse(line);
  const subjects = new Set();
  const patterns = new Set();
  const root = "https://example.invalid/root";
  const bases = new Set([root, ...Object.keys(resources)]);
  const refs = new Set();
  function visit(x, source, base) {
    if (typeof x === "string" && !source) subjects.add(x);
    if (!x || typeof x !== "object") return;
    if (source && typeof x.$id === "string" && URL.canParse(x.$id, base)) {
      refs.add(x.$id);
      const next = new URL(x.$id, base);
      next.hash = "";
      base = next.href;
      bases.add(base);
    }
    for (const [key, value] of Object.entries(x)) {
      if (!source) subjects.add(key);
      if (source && typeof value === "string") {
        if (key === "pattern") patterns.add(value);
        if (key === "$ref" || key === "$dynamicRef") refs.add(value);
      }
      if (source && key === "patternProperties") {
        for (const pattern of Object.keys(value)) patterns.add(pattern);
      }
      visit(value, source, base);
    }
  }
  visit(schema, true, root);
  for (const [uri, doc] of Object.entries(resources)) visit(doc, true, uri);
  visit(instances, false);
  const matches = [];
  for (const pattern of patterns) {
    const re = new RegExp(pattern, "u");
    for (const text of subjects) if (re.test(text)) matches.push([pattern, text]);
  }
  const rows = [];
  for (const base of bases) {
    for (const ref of refs) {
      if (!URL.canParse(ref, base)) continue;
      const addr = new URL(ref, base);
      const name = decodeURIComponent(addr.hash.slice(1));
      addr.hash = "";
      rows.push([base, ref, addr.href, name]);
    }
  }
  console.log(JSON.stringify([rows, matches]));
}
