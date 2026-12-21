"""Compare the registered html5lib case, including both error locations."""

import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
import standards

_, claims, suites = standards.load()
pin = suites["html"]
fixture = os.getenv("WEBLIB_HTML_SUITE")
if fixture:
    data = Path(fixture).read_bytes()
    if hashlib.sha256(data).hexdigest() != pin["sha256"]:
        raise ValueError("unexpected html5lib tokenizer fixture")
else:
    data = standards.pinned(pin)

cases = json.loads(data)["tests"]
refs = claims["html.token.duplicate"]["tests"]
if not refs:
    raise ValueError("missing duplicate attribute test")
for ref in refs:
    if ref["suite"] != "html":
        raise ValueError(f"unsupported fixture {ref}")
    case, = (t for t in cases if t["description"] == ref["case"])
    expected = {k: case[k] for k in ("output", "errors")}
    actual = json.loads(subprocess.check_output(
        ["lake", "env", "lean", "--run", "Interop/Html/Attributes.lean", case["input"]], cwd=ROOT))
    if actual != expected:
        raise AssertionError(f"{case['description']}: {expected=} {actual=}")
    print(f"html5lib: {case['description']} passed")
