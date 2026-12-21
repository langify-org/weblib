"""Exercise the native example across Lean and Python's JSON implementations."""

import json
import subprocess
from decimal import Decimal
from pathlib import Path

store = Path(__file__).resolve().parents[1] / ".lake/build/bin/store"


def exchange(document):
    return subprocess.check_output([store], input=document.encode("utf-8"))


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
