"""Run pinned html5lib tokenizer fixtures on the Lean implementation."""

from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
import standards


def load(name, pin):
    directory = os.getenv("WEBLIB_HTML_SUITES")
    if directory:
        data = (Path(directory) / name).read_bytes()
        if hashlib.sha256(data).hexdigest() != pin["sha256"]:
            raise ValueError(f"{name}: fixture hash mismatch")
    else:
        data = standards.pinned(pin)
    return json.loads(data)["tests"]


def unescape(value):
    if isinstance(value, str):
        return re.sub(r"\\u([0-9a-fA-F]{4})", lambda m: chr(int(m[1], 16)), value)
    if isinstance(value, list):
        return [unescape(v) for v in value]
    if isinstance(value, dict):
        return {unescape(k): unescape(v) for k, v in value.items()}
    return value


def diagnostic(s, offset, code):
    if not 0 <= offset <= len(s):
        raise ValueError(f"invalid scalar offset {offset} in {s!r}")
    # The fixture counts UTF-16 units, including two for non-BMP characters.
    line = s[s.rfind("\n", 0, offset) + 1:offset]
    return dict(line=s.count("\n", 0, offset) + 1, col=1 + len(line.encode("utf-16-le")) // 2, code=code)


def run(name, cases):
    pairs = []
    skipped = 0
    for t in cases:
        if t.get("doubleEscaped"):
            t = dict(t, input=unescape(t["input"]), output=unescape(t["output"]))
        if re.search(r"[\ud800-\udfff]", t["input"]):
            # A Lean Char can only represent a Unicode scalar.
            skipped += 1
            continue
        pairs.extend((t, state) for state in t.get("initialStates", ["Data state"]))
    data = [[t["input"], [state, t.get("lastStartTag")]] for t, state in pairs]
    lines = subprocess.check_output([ROOT / ".lake/build/bin/htmlSuite"],
                                    input=json.dumps(data, ensure_ascii=False).encode()).splitlines()
    differences = Counter()
    for (t, state), raw in zip(pairs, lines, strict=True):
        actual = json.loads(raw)
        s = t["input"].replace("\r\n", "\n").replace("\r", "\n")
        actual["errors"] = [diagnostic(s, *e) for e in actual["errors"]]
        expected = dict(output=t["output"], errors=t.get("errors", []))
        if actual == expected:
            continue
        # test3 reports the first space. The processing instruction data
        # state reports the error on EOF. Account for these exact pairs
        # separately, checking both locations and the entire token stream.
        code = "eof-in-processing-instruction"
        if (name == "html-test3" and state == "Data state"
                and expected == dict(output=[], errors=[diagnostic(s, 3, code)])
                and actual == dict(output=[], errors=[diagnostic(s, len(s), code)])):
            differences[s] += 1
        else:
            raise AssertionError(f"{name} {t['description']} {state} {s!r}: {expected=} {actual=}")
    known = Counter()
    if name == "html-test3":
        known.update({f"<?{c} {c}": 2 for c in "abyzABY"})
        known.update(["<?Z Z", "<?Z Z?"])
    if differences != known or skipped != (4 if name == "html-unicodecharsproblematic" else 0):
        raise AssertionError(f"{name}: review changed exceptions {differences=} {skipped=}")
    return Counter(exact=len(pairs) - differences.total(), location=differences.total(), non_scalar=skipped)


if __name__ == "__main__":
    _, _, suites = standards.load()
    total = Counter()
    for name, pin in sorted(suites.items()):
        if name == "html" or name.startswith("html-"):
            counts = run(name, load(name, pin))
            total.update(counts)
            print(f"{name}: {dict(counts)}")
    print(f"html5lib tokenizer: {dict(total)}")
