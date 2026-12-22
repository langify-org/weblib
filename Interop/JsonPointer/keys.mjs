import { observations } from "../observations.mjs";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";

// Independent reading of RFC 6901. The root differs from rejection.
function decode(text) {
  if (text === "") return [];
  if (!text.startsWith("/") || /~(?![01])/.test(text)) return null;
  return text.slice(1).split("/").map(key => key.replaceAll("~1", "/").replaceAll("~0", "~"));
}

const input = readFileSync(0, "utf8");
const lines = text => text.trimEnd().split("\n").map(line => JSON.parse(line));
const read = exe => lines(execFileSync(exe, { input, encoding: "utf8", timeout: 10000 }));
const actual = read(".lake/build/bin/pointerSuite");
const pointers = lines(input);
assert.deepEqual(actual, pointers.map(decode));
if (process.env.WEBLIB_POINTER_PEER) assert.deepEqual(actual, read(process.env.WEBLIB_POINTER_PEER));

if (process.env.WEBLIB_OBSERVATIONS) {
  const version = execFileSync(process.env.WEBLIB_POINTER_PEER, ["--version"], { encoding: "utf8" }).trim();
  observations("JsonPointer", pointers, {
    peers: ["nlohmann-json"],
    implementation: "nlohmann/json " + version, model: "JavaScript key decoder",
    predicates: {
      root: s => s === "",
      nested: s => decode(s)?.length > 1,
      rejected: s => decode(s) === null,
      tilde: s => decode(s) && s.includes("~0"),
      slash: s => decode(s) && s.includes("~1"),
      unicode: s => decode(s) && /[^\x00-\x7f]/.test(s),
    },
  });
}
