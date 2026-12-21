"""Compare the complete static tree in every pinned WPT parsing case."""

from collections import Counter
import difflib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
import html_tree_cases
import standards


def render(nodes, level=0):
    pad = "| " + "  " * level
    for kind, *fields in nodes:
        if kind in ("element", "template"):
            name, attrs, children = fields
            yield f"{pad}<{name}>"
            for k, v in sorted(attrs, key=lambda pair: pair[0].encode("utf-16-be")):
                yield f'{pad}  {k}="{v}"'
            if kind == "template":
                yield f"{pad}  content"
            yield from render(children, level + 1 + (kind == "template"))
        elif kind == "text":
            yield f'{pad}"{fields[0]}"'
        elif kind == "comment":
            yield f"{pad}<!-- {fields[0]} -->"
        elif kind == "pi":
            yield f"{pad}<?{fields[0]} {fields[1]}?>"
        elif kind == "doctype":
            name, public, system = fields
            ids = f' "{public}" "{system}"' if name and (public or system) else ""
            yield f"{pad}<!DOCTYPE {name}{ids}>"
        else:
            raise ValueError(kind)


def main():
    pin = standards.read(ROOT / "tests/wpt-html/upstream.json")
    standards.check_fixture(pin, "wpt-html")
    counts = Counter()
    runs = []
    for ref, (raw, context, on, off, tree) in html_tree_cases.records(pin, standards.fetch):
        counts["fragments" if context else "documents"] += 1
        for scripting in (False, True):
            if (on and not scripting) or (off and scripting):
                continue
            host = ref.startswith("scripted_")
            counts["host" if host else "static"] += 1
            runs.append((ref, [raw, [scripting, [host, context]]], tree))
    feed = json.dumps([r[1] for r in runs], ensure_ascii=False).encode()
    data = subprocess.check_output([ROOT / ".lake/build/bin/htmlTreeSuite"], input=feed)
    failures = []
    for (ref, args, expected), line in zip(runs, data.splitlines(), strict=True):
        nodes = json.loads(line)
        if not isinstance(nodes, list):
            raise AssertionError(f"{ref}: {nodes}")
        actual = "\n".join(render(nodes))
        if actual == expected:
            counts["exact"] += 1
        else:
            counts["different"] += 1
            failures.append((ref, args, expected, actual))
    print(f"WPT tree construction: {dict(counts)}")
    if failures:
        for ref, args, expected, actual in failures:
            print(ref, repr(args))
            print("\n".join(difflib.unified_diff(expected.splitlines(), actual.splitlines(), n=2)))
        raise SystemExit(1)


if __name__ == "__main__":
    main()
