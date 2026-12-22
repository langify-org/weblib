import { observations } from "../observations.mjs";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";

const input = readFileSync(0, "utf8");
const lines = text => text.trimEnd().split("\n").map(line => JSON.parse(line));
const options = { input, encoding: "utf8", timeout: 60000 };
const actual = lines(execFileSync(".lake/build/bin/abnfSuite", [], options));
const peer = lines(execFileSync("python3", ["Interop/Abnf/peer.py"], {
  ...options, env: { ...process.env, PYTHONPATH: process.env.WEBLIB_ABNF_PEER, ABNF_NO_RUST: "1" },
}));
assert.deepEqual(actual, peer);
const rows = lines(input).map(([source], i) => ({ source, original: actual[i][0], result: actual[i][1] }));
assert.equal(rows.length, actual.length);
const accepts = ({original, result}) => Array.isArray(original) && original.includes(true) &&
  Array.isArray(result) && result.includes(true);
const tested = re => row => accepts(row) && re.test(row.source);
observations("Abnf", rows, {
  peers: ["python-abnf"],
  implementation: "Python abnf 2.5.1 · RFC 5234 rulelist and updated parser",
  predicates: {
    names: tested(/PART-\d+/),
    invalidName: row => row.result === false && row.source.startsWith("9"),
    badEnding: row => row.result === false && row.source.endsWith("\n") && !row.source.endsWith("\r\n"),
    invalidLiteral: row => row.result === false && row.source.includes('\t"'),
    binary: tested(/%b[01]+\./),
    decimal: tested(/%d\d+\./),
    hex: tested(/%x\w+\./),
    rejected: row => row.original === false && row.result === false,
    folded: tested(/;\w+\r\n /),
    default: row => /^RoOt = "\w+"\r\n$/.test(row.source) && row.original[0] && row.original[1] && row.result[0] && row.result[1],
    sensitive: row => /%s"/i.test(row.source) && row.original === false && row.result[0] && !row.result[1],
    insensitive: row => /%i"/i.test(row.source) && row.original === false && row.result[0] && row.result[1],
    extension: row => row.source.includes("=/") && row.result[0] && row.result[1],
    series: tested(/%[bdx]\w+\./),
    range: tested(/%d\d+-\d+/),
    bounded: tested(/\d\*\d/),
    exact: tested(/\d\(/),
    option: tested(/\["/),
    group: tested(/\(.*\/.*\)/),
    precedence: tested(/%x21 \/ "/),
    core: tested(/\b[A-Z]+\r\n$/),
  },
}, {
  peers: ["python-abnf"],
  implementation: "Python abnf 2.5.1 · shared prose syntax via ABNFGrammarRule",
  predicates: {
    prose: row => row.original === true && row.result === true && row.source.includes("<"),
    foldedDefinition: row => row.original === true && row.result === true && row.source.includes("\r\n  ="),
  },
});
