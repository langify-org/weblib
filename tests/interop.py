"""Exercise native programs from an independent JSON implementation and models."""

import json
import random
import re
import subprocess
import sys
from decimal import Decimal
from pathlib import Path

BIN = Path(__file__).resolve().parent.parent / ".lake/build/bin"


def exchange(document, name="store"):
    return subprocess.check_output([BIN / name], input=document.encode("utf-8"), timeout=10)


def read(data):
    return json.loads(data, parse_float=Decimal)


def run(name, value):
    return read(exchange(json.dumps(value), name))


def check(seed, label, sample, observe, minimum=0):
    """Delete a character or call at a time, recomputing the model on every retry."""
    def mismatch(value):
        try:
            expected, actual = observe(value)
            if expected != actual:
                return f"expected={expected!r}, got={actual!r}"
        except (ValueError, subprocess.SubprocessError) as exc:
            return str(exc)
        return None

    failure = mismatch(sample)
    if failure is None:
        return
    i = 0
    while len(sample) > minimum and i < len(sample):
        smaller = sample[:i] + sample[i + 1:]
        result = mismatch(smaller)
        if result is None:
            i += 1
        else:
            sample, failure, i = smaller, result, 0
    raise AssertionError(f"{label}, seed={seed}, reduced input={sample!r}, {failure}")


# JSON Pointer. Exercise the derived Lean parser over the native JSON channel.
def pointer(rng):
    def key():
        alphabet = "a01/~京🌱\n\0\\\""
        return "".join(rng.choices(alphabet, k=rng.randrange(10)))

    path = [key() for _ in range(rng.randrange(6))]
    text = "".join("/" + k.replace("~", "~0").replace("/", "~1") for k in path)
    return rng.choice([text, text, "x" + text, text + "/~", text + "/~2", "/" + key()])


def compare_pointer(text):
    if text == "":
        keys = []
    elif not text.startswith("/") or re.search(r"~(?![01])", text):
        keys = None
    else:
        keys = [k.replace("~1", "/").replace("~0", "~") for k in text[1:].split("/")]
    return keys, run("pointerSuite", text)


# JSON-RPC. Model the specific sequential store implementation.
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


def properties(seed):
    rng = random.Random(seed)
    for _ in range(48):
        batch = [generate(rng) for _ in range(rng.randint(1, 24))]
        check(seed, "store", batch, compare_batch, minimum=1)
    for _ in range(128):
        check(seed, "pointer", pointer(rng), compare_pointer)
    print(f"Native differential checks: 48 store batches, 128 pointers (seed {seed})")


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

    for schema, category in [
        ({"$schema": "http://json-schema.org/draft-07/schema#"}, "unsupported"),
        ({"anyOf": [True, {"$ref": "https://example.org/never-fetch"}]}, "unsupported"),
        ({"type": "string", "pattern": "."}, "unsupported"),
        ({"type": ["string", "string"]}, "invalid"),
        ({"properties": {"x": 42}}, "invalid"),
        ({"oneOf": []}, "invalid"),
        ({"multipleOf": 0}, "invalid"),
    ]:
        diagnostic = run("validate", {"schema": schema, "instances": [None]})["error"]
        while "cause" in diagnostic:
            diagnostic = diagnostic["cause"]
        assert category in diagnostic, (schema, diagnostic)

    # Accepted, rejected, and silent calls share one transport and one checked input type.
    call = {"jsonrpc": "2.0", "method": "greet"}
    batch = [
        {**call, "id": "1", "params": {"name": "Shin"}},
        {**call, "id": 2, "params": {"name": ""}},
        {**call, "params": {"name": "World"}},
        {**call, "id": None, "params": {"name": "Shin", "extra": 0}},
    ]
    responses = run("greet", batch)
    assert responses[0] == {"jsonrpc": "2.0", "id": "1", "result": "Hello, Shin"}
    assert [r["id"] for r in responses] == ["1", 2, None]
    assert all(r["error"]["code"] == -32602 for r in responses[1:])


if __name__ == "__main__":
    boundaries()
    properties(int(sys.argv[1]) if len(sys.argv) > 1 else 20261221)
