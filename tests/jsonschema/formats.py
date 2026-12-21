"""Compare individual proved formats with the pinned assertion fixtures."""

import json
import subprocess
from collections import Counter

from suite import ROOT, archive, compatible


def examples():
    with archive() as corpus:
        for member in corpus:
            _, _, name = member.name.partition("/validation/tests/")
            if name not in {"format-uri.json", "format-uri-reference.json", "format-json-pointer.json"}:
                continue
            for group in json.load(corpus.extractfile(member))["tests"]:
                if not compatible(group.get("compatibility", "0")):
                    continue
                if "format-assertion" in group.get("tags", []):
                    for test in group["tests"]:
                        yield group["schema"]["format"], test["data"], test["valid"]


def compare():
    rows = list(examples())
    payload = "".join(json.dumps([name, text]) + "\n" for name, text, _ in rows)
    output = subprocess.check_output(
        ["lake", "env", "lean", "--run", "tests/jsonschema/Formats.lean"],
        cwd=ROOT, text=True, input=payload, timeout=60)
    counts = Counter()
    for (name, text, expected), line in zip(rows, output.splitlines(), strict=True):
        if json.loads(line) is not expected:
            raise AssertionError((name, text, expected, line))
        counts[name] += 1
    print(f"Individual format assertions: {dict(counts)}")
    assert counts == {"uri": 47, "uri-reference": 25, "json-pointer": 34}


if __name__ == "__main__":
    compare()
