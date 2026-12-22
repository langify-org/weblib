import { observations } from "../observations.mjs";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";

const exchange = input => execFileSync(".lake/build/bin/store", { input, encoding: "utf8", timeout: 10000 });
const error = (code, message, id = null) => ({ jsonrpc: "2.0", id, error: { code, message } });
const invalid = error(-32600, "Invalid Request");

// Model only the generated operations of this sequential server.
function expected(batch) {
  let cell = null;
  const replies = [];
  for (const req of batch) {
    if (!req?.method || typeof req.id === "boolean") {
      replies.push(invalid);
      continue;
    }
    if (req.method === "put") cell = req.params[0];
    if (!("id" in req)) continue;
    const { id, method } = req;
    if (method === "rpc.put") replies.push(error(-32601, "Method not found", id));
    else if (method === "get" && req.params) replies.push(error(-32602, "Invalid params", id));
    else replies.push({ jsonrpc: "2.0", id, result: method === "get" ? cell : null });
  }
  return replies;
}

function boundaries() {
  assert.deepEqual(JSON.parse(exchange("{")), error(-32700, "Parse error"));
  assert.deepEqual(JSON.parse(exchange("[]")), invalid);
  const text = { "改行\n🌱": [null, true, false, '"\\', String.fromCharCode(...Array(32).keys())] };
  const raw = JSON.stringify(text);
  const escaped = raw.replace(/[^\x00-\x7f]/g, c => "\\u" + c.charCodeAt(0).toString(16).padStart(4, "0"));
  const payload = `[0e-100,-1.234567890123456789e-40,123456789012345678901234567890,${raw},${escaped}]`;
  const put = `{"jsonrpc":"2.0","method":"put","params":[${payload}]}`;
  const get = '{"jsonrpc":"2.0","method":"get","id":0e-100}';
  assert.equal(exchange(put), "");
  // Compare decimal tokens at their exact scale, before binary64 rounding.
  function exact(_, value, context) {
    if (typeof value !== "number") return value;
    const [digits, exp = "0"] = context.source.split(/e/i);
    const [whole, fraction = ""] = digits.split(".");
    const mantissa = BigInt(whole + fraction);
    return mantissa === 0n ? 0n : [mantissa, Number(exp) - fraction.length];
  }
  assert.deepEqual(JSON.parse(exchange(`[${put},${get}]`), exact),
    [{ jsonrpc: "2.0", id: 0n, result: JSON.parse(payload, exact) }]);
}

if (process.argv[2] === "boundaries") boundaries();
else {
  const batches = [];
  for (const input of readFileSync(0, "utf8").split("\n")) {
    const batch = JSON.parse(input);
    const replies = expected(batch);
    const output = exchange(input);
    if (replies.length) assert.deepEqual(JSON.parse(output), replies);
    else assert.equal(output, "");
    batches.push({ batch, replies });
  }
  const errorCode = code => ({ replies }) => replies.some(reply => reply.error?.code === code);
  observations("JsonRpc", batches, {
    model: "JavaScript sequential store",
    predicates: {
      notification: ({ batch }) => batch.some(r => r?.method && !("id" in r)),
      silent: ({ replies }) => replies.length === 0,
      nullId: ({ replies }) => replies.some(r => r.id === null && "result" in r),
      success: ({ replies }) => replies.some(r => r.id !== null && "result" in r),
      mixed: ({ replies }) => replies.some(r => r.error) && replies.some(r => "result" in r),
      invalid: errorCode(-32600),
      method: errorCode(-32601),
      params: errorCode(-32602),
    },
  });
}
