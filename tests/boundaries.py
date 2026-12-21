"""Check error boundaries that valid-schema fixtures do not exercise."""

import json
from pathlib import Path
import subprocess

BIN = Path(__file__).resolve().parents[1] / ".lake/build/bin"


def run(name, value):
    return json.loads(subprocess.check_output(
        [BIN / name], input=json.dumps(value).encode(), timeout=10))


for schema, category in [
    ({"$schema": "http://json-schema.org/draft-07/schema#"}, "unsupported"),
    ({"anyOf": [True, {"$ref": "https://example.org/never-fetch"}]}, "unsupported"),
    ({"type": "string", "pattern": "."}, "unsupported"),
    ({"type": ["string", "string"]}, "invalid"),
    ({"properties": {"x": 42}}, "invalid"),
    ({"oneOf": []}, "invalid"),
    ({"multipleOf": 0}, "invalid"),
]:
    error = run("validate", {"schema": schema, "instances": [None]})["error"]
    while "cause" in error:
        error = error["cause"]
    assert category in error, (schema, error)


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
