"""Exercise the document semantics on the same corpus as the smaller compiler."""

import json
import subprocess

from suite import ROOT, cases, encode


def compare():
    corpus = list(cases())
    requests = [[group["schema"], [test["data"] for test in group["tests"]],
                 group.get("externalSchemas", {})] for _, group in corpus]
    data = "".join(encode(req) + "\n" for req in requests)
    # Preserve the original number tokens. Node only supplies positive regex matches.
    tables = subprocess.check_output(["node", ROOT / "tests/jsonschema/regex.mjs"],
                                     text=True, input=data, timeout=60)
    lines = [raw[:-1] + "," + row + "]" for raw, row in
             zip(data.split("\n")[:-1], tables.split("\n")[:-1], strict=True)]
    output = subprocess.check_output([ROOT / ".lake/build/bin/documentSuite"], text=True,
                                     input="\n".join(lines) + "\n", timeout=60)
    count = 0
    errors = []
    for (name, group), line in zip(corpus, output.splitlines(), strict=True):
        actual = json.loads(line)
        expected = [t["valid"] for t in group["tests"]]
        if actual != expected:
            errors.append((name, group["description"], actual, expected))
        else:
            count += len(expected)
    print(f"Draft 2020-12 document semantics: {count} matched")
    for error in errors:
        print(error)
    if errors or count != 1392:
        raise SystemExit(1)


if __name__ == "__main__":
    compare()
