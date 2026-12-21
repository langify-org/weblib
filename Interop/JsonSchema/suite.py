"""Use one pinned corpus for the CLI, document semantics and format assertions."""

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
BIN = ROOT / ".lake/build/bin"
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
    """Read each fixture once. Keep annotation and assertion dialects separate."""
    numeric = {"optional/bignum.json", "optional/float-overflow.json",
               "optional/zero-terminated-floats.json"}
    with archive() as suite:
        for member in suite:
            _, sep, name = member.name.partition("/validation/tests/")
            if not sep or not name.endswith(".json") or ("/" in name and name not in numeric):
                continue
            groups = json.load(suite.extractfile(member), parse_float=Decimal)["tests"]
            for index, group in enumerate(groups):
                if compatible(group.get("compatibility", "0")):
                    yield name, index, group


def encode(value):
    if isinstance(value, Decimal):
        return str(value)
    if isinstance(value, list):
        return "[" + ",".join(map(encode, value)) + "]"
    if isinstance(value, dict):
        return "{" + ",".join(json.dumps(k) + ":" + encode(v) for k, v in value.items()) + "}"
    return json.dumps(value)


def exchange(command, requests):
    payload = "".join(encode(req) + "\n" for req in requests)
    output = subprocess.check_output(command, input=payload, text=True, timeout=60)
    # Split only on the wire delimiter. U+2028 can occur in a JSON string.
    return [json.loads(line) for line in output.removesuffix("\n").split("\n")]


def cause(result):
    error = result["error"]
    while isinstance(error, dict) and "cause" in error:
        error = error["cause"]
    return error


def coverage(label, matched, total, unit="cases"):
    print(f"| {label} | {matched:,} / {total:,} ({matched / total:.1%}) | {total - matched:,} unsupported {unit} |")


def compare(corpus):
    """Compare both Lean paths with upstream, never passing them the verdicts."""
    requests = [[g["schema"], [t["data"] for t in g["tests"]], g.get("externalSchemas", {})]
                for _, _, g in corpus]
    cli = exchange([BIN / "validate"], ({"schema": s, "instances": xs} for s, xs, _ in requests))
    # Only the regex matches come back from Node. Decimal values stay in Python.
    tables = exchange(["node", Path(__file__).with_name("regex.mjs")], requests)
    docs = exchange([BIN / "documentSuite"],
                    (row + [table] for row, table in zip(requests, tables, strict=True)))

    # Addresses in the pinned files, before filtering by dialect or tag.
    known = json.loads(Path(__file__).with_name("unsupported.json").read_text())
    skipped = Counter()
    total = 0
    for (name, index, group), result, verdicts in zip(corpus, cli, docs, strict=True):
        tests = group["tests"]

        def verify(source, actual):
            if not isinstance(actual, list) or len(actual) != len(tests):
                raise AssertionError((source, name, group["description"], actual))
            for test, answer in zip(tests, actual):
                if answer is not test["valid"]:
                    raise AssertionError((source, name, group["description"], test, answer))

        verify("document", verdicts)
        total += len(tests)
        if "error" in result:
            reason = cause(result)
            if not isinstance(reason, dict) or "unsupported" not in reason:
                raise AssertionError((name, group["description"], result))
            if index not in known.get(name, []):
                raise AssertionError(f"Lost CLI coverage: {name}#/tests/{index} {group['description']} {reason}")
            skipped[reason["unsupported"]] += len(tests)
        else:
            verify("validate", result["valid"])
    assert total == 1392
    coverage("Schema · document", total, total)
    coverage("Schema · CLI", total - skipped.total(), total)
    print("First unsupported feature per case:", dict(sorted(skipped.items())))


def formats(groups):
    # Send every assertion to Lean. Only provedFormats decides what can run.
    rows = [(g["schema"]["format"], t["data"], t["valid"])
            for _, _, g in groups if "format-assertion" in g.get("tags", [])
            for t in g["tests"]]
    answers = exchange([BIN / "formatSuite"], ([name, s] for name, s, _ in rows))
    available = Counter(name for name, _, _ in rows)
    matched = Counter()
    for (name, text, valid), answer in zip(rows, answers, strict=True):
        if answer is None:
            continue
        if answer is not valid:
            raise AssertionError((name, text, valid, answer))
        matched[name] += 1
    # A supported format must answer every case, including negative ones.
    assert matched >= Counter({"uri": 47, "uri-reference": 25, "json-pointer": 34})
    assert all(n == available[name] for name, n in matched.items())
    coverage("Schema · format", matched.total(), len(rows))
    coverage("Schema · format names", len(matched), len(available), "names")
    print("Formats checked:", dict(sorted(matched.items())))
    print("Formats pending:", dict(sorted((available - matched).items())))


def diagnostics():
    cases = [
        ({"$schema": "http://json-schema.org/draft-07/schema#"}, "unsupported"),
        ({"anyOf": [True, {"$ref": "https://example.org/never-fetch"}]}, "unsupported"),
        ({"type": "string", "pattern": "."}, "unsupported"),
        ({"type": ["string", "string"]}, "invalid"),
        ({"properties": {"x": 42}}, "invalid"),
        ({"oneOf": []}, "invalid"),
        ({"multipleOf": 0}, "invalid"),
    ]
    replies = exchange([BIN / "validate"], ({"schema": s, "instances": [None]} for s, _ in cases))
    for (schema, category), reply in zip(cases, replies, strict=True):
        assert category in cause(reply), (schema, reply)


if __name__ == "__main__":
    diagnostics()
    groups = list(cases())
    compare([(file, i, g) for file, i, g in groups if set(g.get("tags", [])) <= {"format-annotation"}])
    formats(groups)
