// Shared process adapter for the RFC 9110 and 9112 differential suites.
// The Python side receives only the generated cases and a rule selection.
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import assert from "node:assert/strict";
import { observations } from "./observations.mjs";

export function compare(suite, rules, check, ...groups) {
  const input = readFileSync(0,"utf8");
  const lines = text => text.trimEnd().split("\n").map(line => JSON.parse(line));
  const options = { input, encoding: "utf8", timeout: 120000, maxBuffer: 64 << 20 };
  const cases = lines(input);
  const binary = suite[0].toLowerCase()+suite.slice(1)+"Suite";
  const actual = lines(execFileSync(".lake/build/bin/"+binary, [], options));
  assert.equal(actual.length,cases.length);
  const grammar = rules && lines(execFileSync("python3",
    ["Interop/http_rules.py",JSON.stringify(rules)], {
      ...options, env:{...process.env,PYTHONPATH:process.env.WEBLIB_ABNF_PEER,ABNF_NO_RUST:"1"},
    }));
  if (rules) assert.equal(grammar.length,cases.length);
  const rows = cases.map((r,i) => {
    try {
      const a = actual[i];
      const extra = check(r,a,grammar?.[i]);
      return {...r,a,...extra};
    } catch (error) {
      console.error(JSON.stringify(r));
      throw error;
    }
  });
  observations(suite,rows,...groups);
}
