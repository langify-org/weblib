// Compare two native entry points on the same pinned 2020-12 cases.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import pin from "./upstream.json" with { type: "json" };
import gaps from "./unsupported.json" with { type: "json" };
import { regexMatches } from "./regex.mjs";

function fixtures() {
  const path = process.env.WEBLIB_SCHEMA_SUITE ?? `.lake/suite-${pin.sha256}.tar.gz`;
  const download = !process.env.WEBLIB_SCHEMA_SUITE && !existsSync(path);
  const input = download ? execFileSync("curl", ["-fsSL", "--max-time", "60", pin.url]) : readFileSync(path);
  assert.equal(createHash("sha256").update(input).digest("hex"), pin.sha256);
  if (download) writeFileSync(path, input);
  const dir = mkdtempSync(tmpdir() + "/weblib-");
  try {
    execFileSync("tar", ["-xz", "--strip-components=3", "-C", dir, "--wildcards", "*/validation/tests/*"], { input });
    const files = readdirSync(dir).filter(f => f.endsWith(".json"));
    files.push("optional/bignum.json", "optional/float-overflow.json", "optional/zero-terminated-floats.json");
    return files.flatMap(file => {
      // Forward the original numeric tokens, even outside binary64 range.
      const data = JSON.parse(readFileSync(`${dir}/${file}`, "utf8"), (_, v, context) =>
        typeof v === "number" ? JSON.rawJSON(context.source) : v);
      return data.tests.map((g, i) => ({ file, i, ...g })).filter(g => compatible(g.compatibility));
    });
  } finally {
    rmSync(dir, { recursive: true });
  }
}

// Follow validation/README.md in the pinned release.
function compatible(constraints = "0") {
  let matches;
  for (const term of constraints.split(",")) {
    const year = Number(term.replace(/^<?=/, ""));
    matches = term.startsWith("<=") ? 2020 <= year : term.startsWith("=") ? 2020 === year : 2020 >= year;
    if (2020 <= year) break;
  }
  return matches;
}

function exchange(bin, rows) {
  const input = rows.map(row => JSON.stringify(row) + "\n").join("");
  const wire = execFileSync(`.lake/build/bin/${bin}`, { input, encoding: "utf8", timeout: 60000 });
  const answers = wire.trimEnd().split("\n").map(line => JSON.parse(line));
  assert.equal(answers.length, rows.length, bin);
  return answers;
}

function cause({ error }) {
  while (error?.cause) error = error.cause;
  return error;
}

function coverage(label, passed, total) {
  const percentage = (100 * passed / total).toFixed(1);
  console.log(`| Schema · ${label} | ${passed} / ${total} (${percentage}%) | ${total - passed} unsupported |`);
}

function compare(groups) {
  const requests = groups.map(g => ({ schema: g.schema, instances: g.tests.map(t => t.data) }));
  const cli = exchange("validate", requests);
  const docs = exchange("documentSuite", requests.map(({schema, instances}, i) => {
    const resources = groups[i].externalSchemas ?? {};
    return [schema, instances, resources, regexMatches(schema, instances, resources)];
  }));
  let total = 0, passed = 0;
  const pending = new Map();
  for (const [k, {file, i, description, tests}] of groups.entries()) {
    const label = `${file}#/tests/${i} ${description}`;
    const expected = tests.map(t => t.valid);
    total += tests.length;
    assert.deepEqual(docs[k], expected, "document " + label);
    if ("error" in cli[k]) {
      const feature = cause(cli[k])?.unsupported;
      assert.equal(typeof feature, "string", label);
      assert(gaps[file]?.includes(i), "Lost CLI coverage: " + label);
      pending.set(feature, (pending.get(feature) ?? 0) + tests.length);
    } else {
      assert.deepEqual(cli[k].valid, expected, "validate " + label);
      passed += tests.length;
    }
  }
  assert.equal(total, 1392);
  coverage("document", total, total);
  coverage("CLI", passed, total);
  console.log("First unsupported feature per case:", Object.fromEntries(pending));
}

function formats(groups) {
  const rows = groups.flatMap(g => g.tests.map(t => [g.schema.format, t.data, t.valid]));
  const results = exchange("formatSuite", rows.map(([name, text]) => [name, text]));
  const available = new Set(), pending = new Map(), matched = new Map();
  for (const [i, [name, text, valid]] of rows.entries()) {
    available.add(name);
    const counts = results[i] === null ? pending : matched;
    if (counts === matched) assert.equal(results[i], valid, name + " " + text);
    counts.set(name, (counts.get(name) ?? 0) + 1);
  }
  assert.equal(matched.size + pending.size, available.size);
  const baseline = { date: 76, uuid: 23, uri: 47, "uri-reference": 25, "json-pointer": 34, "relative-json-pointer": 29 };
  for (const [name, n] of Object.entries(baseline))
    assert.equal(matched.get(name), n, name);
  coverage("format", results.filter(r => r !== null).length, rows.length);
  coverage("format names", matched.size, available.size);
  for (const [name, count] of [...matched].sort())
    console.log(`| Schema · ${name} | ${count} matched | published format cases |`);
  console.log("Formats pending:", Object.fromEntries(pending));
}

const diagnostics = [
  [{ $schema: "http://json-schema.org/draft-07/schema#" }, "unsupported"],
  [{ anyOf: [true, { $ref: "https://example.org/never-fetch" }] }, "unsupported"],
  [{ type: "string", pattern: "." }, "unsupported"],
  [{ type: ["string", "string"] }, "invalid"],
  [{ properties: { x: 42 } }, "invalid"],
  [{ oneOf: [] }, "invalid"],
  [{ multipleOf: 0 }, "invalid"],
];
const replies = exchange("validate", diagnostics.map(([schema]) => ({ schema, instances: [null] })));
diagnostics.forEach(([, category], i) => assert(category in cause(replies[i])));

const groups = fixtures();
compare(groups.filter(g => (g.tags ?? []).every(t => t === "format-annotation")));
formats(groups.filter(g => g.tags?.includes("format-assertion")));
