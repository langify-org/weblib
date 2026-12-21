// Cross-standard example. The nonempty name is a method policy.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";

const call = { jsonrpc: "2.0", method: "greet" };
const batch = [
  { ...call, id: "1", params: { name: "Shin" } },
  { ...call, id: 2, params: { name: "" } },
  { ...call, params: { name: "World" } },
  { ...call, id: null, params: { name: "Shin", extra: 0 } },
];
const replies = JSON.parse(execFileSync(".lake/build/bin/greet", {
  input: JSON.stringify(batch), encoding: "utf8", timeout: 10000,
}));
assert.deepEqual(replies[0], { jsonrpc: "2.0", id: "1", result: "Hello, Shin" });
assert.deepEqual(replies.map(r => r.id), ["1", 2, null]);
for (const reply of replies.slice(1)) assert.equal(reply.error.code, -32602);
console.log("| Greeting (Node.js) | 1 batch | 1 success, 2 invalid params, 1 silent notification |");
