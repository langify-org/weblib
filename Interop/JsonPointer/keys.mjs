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
assert.deepEqual(actual, lines(input).map(decode));
if (process.env.WEBLIB_POINTER_PEER) assert.deepEqual(actual, read(process.env.WEBLIB_POINTER_PEER));
