"""Run the upstream validation suite against the native executable, preserving decimal tokens."""

import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import tarfile
import urllib.request
from collections import Counter
from decimal import Decimal

ROOT = Path(__file__).resolve().parents[2]
PIN = json.loads(Path(__file__).with_name("upstream.json").read_text())


def archive():
    path = Path(os.getenv("WEBLIB_SCHEMA_SUITE", ROOT / ".lake" / f"suite-{PIN['sha256']}.tar.gz"))
    if path.exists():
        raw = path.read_bytes()
    else:
        with urllib.request.urlopen(PIN["url"], timeout=30) as response:
            raw = response.read()
    if hashlib.sha256(raw).hexdigest() != PIN["sha256"]:
        raise ValueError("Unexpected JSON Schema Test Suite archive")
    if not path.exists():
        path.write_bytes(raw)
    return tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz")


def compatible(constraints):
    # Follow validation/README.md in the pinned suite. Dates are represented by years.
    for term in constraints.split(","):
        version = int(term.lstrip("<="))
        if term.startswith("<="):
            matches = 2020 <= version
        elif term.startswith("="):
            matches = 2020 == version
        else:
            matches = 2020 >= version
        if 2020 <= version:
            break
    return matches


def cases():
    numeric = {"optional/bignum.json", "optional/float-overflow.json",
               "optional/zero-terminated-floats.json"}
    with archive() as suite:
        for member in suite:
            _, sep, name = member.name.partition("/validation/tests/")
            if not sep or not name.endswith(".json") or ("/" in name and name not in numeric):
                continue
            groups = json.load(suite.extractfile(member), parse_float=Decimal)["tests"]
            for group in groups:
                if not compatible(group.get("compatibility", "0")):
                    continue
                if not set(group.get("tags", [])) <= {"format-annotation"}:
                    continue
                yield name, group


def encode(value):
    if isinstance(value, Decimal):
        return str(value)
    if isinstance(value, list):
        return "[" + ",".join(map(encode, value)) + "]"
    if isinstance(value, dict):
        return "{" + ",".join(json.dumps(k) + ":" + encode(v) for k, v in value.items()) + "}"
    return json.dumps(value)


def run(corpus):
    lines = [encode({"schema": group["schema"], "instances": [t["data"] for t in group["tests"]]})
             for _, group in corpus]
    output = subprocess.check_output([ROOT / ".lake/build/bin/validate"], text=True,
                                     input="\n".join(lines) + "\n", timeout=60)
    passed = Counter()
    skipped = Counter()
    for (name, group), line in zip(corpus, output.splitlines(), strict=True):
        result = json.loads(line)
        if "error" in result:
            reason = result["error"]
            while isinstance(reason, dict) and "cause" in reason:
                reason = reason["cause"]
            if not isinstance(reason, dict) or "unsupported" not in reason:
                raise AssertionError((name, group["description"], result))
            skipped[reason["unsupported"]] += len(group["tests"])
            continue
        for test, actual in zip(group["tests"], result["valid"], strict=True):
            if actual is not test["valid"]:
                raise AssertionError((name, group["description"], test, actual))
            passed[name] += 1
    print(f"Draft 2020-12: {sum(passed.values())} passed in {len(passed)} files, "
          f"{sum(skipped.values())} outside the supported fragment")
    print("First unsupported feature per case:", dict(sorted(skipped.items())))
    # A compiler regression must not silently turn a passing case into a skip.
    assert sum(passed.values()) == 920 and sum(skipped.values()) == 472, (passed, skipped)


if __name__ == "__main__":
    run(list(cases()))
