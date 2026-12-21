"""Model the sequential store example, including ordered replies and silence."""

import json
import subprocess
from decimal import Decimal

from Interop.pbt import check


def exchange(document):
    return subprocess.check_output([".lake/build/bin/store"], input=document.encode(), timeout=10)


def read(data):
    return json.loads(data, parse_float=Decimal)


def error(code, message, rid=None):
    return {"jsonrpc": "2.0", "id": rid, "error": {"code": code, "message": message}}


invalid = error(-32600, "Invalid Request")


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


def compare_batch(batch):
    data = exchange(json.dumps([request for request, _ in batch], ensure_ascii=False))
    replies = expected(batch)
    if not replies:
        return b"", data
    # Python compares False and 0 as equal. Compare canonical JSON instead.
    return json.dumps(replies, sort_keys=True), json.dumps(json.loads(data), sort_keys=True)


def batch(rng):
    return [generate(rng) for _ in range(rng.randint(1, 24))]


def boundaries():
    assert read(exchange("{")) == error(-32700, "Parse error")
    assert read(exchange("[]")) == invalid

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


if __name__ == "__main__":
    boundaries()
    check("JSON-RPC batches (Python / store)", 48, batch, compare_batch, minimum=1)
