"""Exercise the native example across Lean and Python's JSON implementations."""

import json
import random
import sys
import subprocess
from decimal import Decimal
from pathlib import Path

store = Path(__file__).resolve().parents[2] / ".lake/build/bin/store"


def exchange(document):
    return subprocess.check_output([store], input=document.encode("utf-8"), timeout=10)


def read(data):
    return json.loads(data, parse_float=Decimal)


# Preserve exact numeric values, escapes, surrogate pairs and nested keys.
# In Lean 4.35, Json.compress alone would print 0e-100 as invalid JSON.
values = ["0e-100", "-1.234567890123456789e-40", "123456789012345678901234567890"]
text = {"改行\n🌱": [None, True, False, '"\\', "".join(map(chr, range(32)))]}
values += [json.dumps(text, ensure_ascii=ascii_only) for ascii_only in (True, False)]
payload = "[" + ",".join(values) + "]"
put = '{"jsonrpc":"2.0","method":"put","params":[' + payload + ']}'
get = '{"jsonrpc":"2.0","method":"get","id":0e-100}'

assert exchange(put) == b""
reply = exchange(f"[{put},{get}]")
assert read(reply) == [{"jsonrpc": "2.0", "id": 0, "result": read(payload)}], reply


def error(code, message, rid=None):
    return {"jsonrpc": "2.0", "id": rid, "error": {"code": code, "message": message}}


invalid = error(-32600, "Invalid Request")
assert read(exchange("{")) == error(-32700, "Parse error")
assert read(exchange("[]")) == invalid


# Generate inputs together with their meaning. No second JSON-RPC decoder is needed.
def generate(rng):
    operation = rng.choice(["get", "put", "rpc.put", "bad params", "invalid"])
    if operation == "invalid":
        return rng.choice([None, [], 0, {}, {"jsonrpc": "2.0", "method": "get", "id": True}]), operation
    request = {"jsonrpc": "2.0", "method": operation}
    if rng.randrange(3):
        request["id"] = rng.choice([None, 0, 1, 1, "1", "🌱"])
    if operation in ("put", "rpc.put"):
        request["params"] = [rng.choice([None, False, rng.randrange(1000), {"x": ["🌱"]}])]
    if operation == "bad params":
        request.update(method="get", params={})
    return request, operation


def expected(batch):
    cell = None
    replies = []
    for request, op in batch:
        if op == "invalid":
            replies.append(invalid)
            continue
        if op == "put":
            cell = request["params"][0]
        if "id" not in request:
            continue
        rid = request["id"]
        if op == "rpc.put":
            replies.append(error(-32601, "Method not found", rid))
        elif op == "bad params":
            replies.append(error(-32602, "Invalid params", rid))
        else:
            replies.append({"jsonrpc": "2.0", "id": rid, "result": cell if op == "get" else None})
    return replies


def document(batch):
    return json.dumps([request for request, _ in batch], ensure_ascii=False)


def matches(batch):
    try:
        data = exchange(document(batch))
        replies = expected(batch)
        if not replies:
            return data == b""
        # Python compares False and 0 as equal. Compare canonical JSON instead.
        return json.dumps(json.loads(data), sort_keys=True) == json.dumps(replies, sort_keys=True)
    except (ValueError, subprocess.SubprocessError):
        return False


seed = int(sys.argv[1]) if len(sys.argv) > 1 else 20261221
rng = random.Random(seed)
for _ in range(48):
    batch = [generate(rng) for _ in range(rng.randint(1, 24))]
    if matches(batch):
        continue
    # Keep the batch nonempty so it always exercises the same protocol rule.
    i = 0
    while len(batch) > 1 and i < len(batch):
        smaller = batch[:i] + batch[i + 1:]
        if matches(smaller):
            i += 1
        else:
            batch, i = smaller, 0
    raise AssertionError(f"seed={seed}, reduced input={document(batch)}, expected={expected(batch)}")
