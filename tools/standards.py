"""Trace public claims to pinned clauses, compiled evidence and review candidates."""

import argparse
import gzip
import hashlib
import json
import re
import subprocess
import sys
from graphlib import TopologicalSorter
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import urlsplit
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parents[1]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(path):
    def unique(pairs):
        require(len(dict(pairs)) == len(pairs), f"{path}: duplicate JSON key")
        return dict(pairs)

    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique)


def strings(xs):
    return all(isinstance(s, str) and s.strip() for s in xs)


def check_pin(pin, name):
    require(isinstance(pin, dict) and strings([pin.get("url"), pin.get("sha256")]),
            f"{name}: missing URL or SHA-256")
    url = urlsplit(pin["url"])
    require(url.scheme == "https" and url.hostname and not url.fragment
            and re.fullmatch("[a-f0-9]{64}", pin["sha256"]),
            f"{name}: expected HTTPS URL and SHA-256")


def check_fixture(pin, name):
    if isinstance(pin, dict) and pin.get("format") == "wpt-tree":
        require(isinstance(pin.get("base"), str) and re.fullmatch(
            r"https://raw\.githubusercontent\.com/web-platform-tests/wpt/[0-9a-f]{40}"
            r"/html/syntax/parsing/resources/", pin["base"]), f"{name}: expected a pinned WPT revision")
        require(isinstance(pin.get("files"), dict) and pin["files"], f"{name}: missing tree files")
        for filename, digest in pin["files"].items():
            require(re.fullmatch(r"[a-zA-Z0-9_-]+\.dat", filename), f"{name}: invalid fixture name")
            check_pin({"url": pin["base"] + filename, "sha256": digest}, name)
    else:
        check_pin(pin, name)


def load(root=ROOT):
    directory = root / "docs/standards"
    sources = {p.stem: read(p) for p in sorted((directory / "sources").glob("*.json"))}
    for name, pin in sources.items():
        check_pin(pin, name)
        require(strings([pin.get("title")]), f"{name}: missing title")
        if "current" in pin or urlsplit(pin["url"]).hostname.endswith(".spec.whatwg.org"):
            require(strings([pin.get("current")]) and
                    re.fullmatch(re.escape(pin["current"]) + "commit-snapshots/[a-f0-9]{40}/",
                                 pin["url"]), f"{name}: expected a WHATWG commit snapshot")

    claims, suites = {}, {}
    text = {"id", "subject", "statement", "scope", "example"}
    lists = {"clauses", "requires", "definitions", "theorems", "implementations"}
    for path in sorted((directory / "claims").glob("*.json")):
        rows = read(path)
        require(isinstance(rows, list) and rows, f"{path}: expected a nonempty array")
        for row in rows:
            require(isinstance(row, dict) and row.keys() == text | lists | {"tests"}
                    and strings(row[k] for k in text), f"{path}: invalid claim fields")
            key = row["id"]
            require(re.fullmatch(r"[a-z][a-z0-9.-]*", key), f"invalid claim id {key}")
            require(key not in sources, f"source and claim share id {key}")
            require(key not in claims, f"duplicate claim {key}")
            claims[key] = row
            for field in lists:
                xs = row[field]
                require(isinstance(xs, list) and strings(xs) and len(set(xs)) == len(xs),
                        f"{key}: invalid or duplicate {field}")
            require(row["clauses"], f"{key}: missing clauses")
            for clause in row["clauses"]:
                source, _, anchor = clause.partition("#")
                require(source in sources and re.fullmatch(r"[^#\s]+", anchor),
                        f"{key}: unknown source or invalid anchor in {clause}")
            require(isinstance(row["tests"], list), f"{key}: expected test references")
            for test in row["tests"]:
                require(isinstance(test, dict) and test.keys() == {"suite", "case"}
                        and strings(test.values()) and re.fullmatch("[a-z0-9-]+", test["suite"]),
                        f"{key}: invalid test reference")
                suite = test["suite"]
                if suite not in suites:
                    pin = read(root / "tests" / suite / "upstream.json")
                    check_fixture(pin, suite)
                    suites[suite] = pin

    require(claims, "empty claim registry")
    for key, row in claims.items():
        missing = set(row["requires"]) - claims.keys()
        require(not missing, f"{key}: unknown dependencies {sorted(missing)}")
    # Unknown predecessors must be rejected before graphlib implicitly adds them.
    graph = TopologicalSorter({k: v["requires"] for k, v in claims.items()})
    return sources, {k: claims[k] for k in graph.static_order()}, suites


def impact(claims, changes):
    """Propagate changes in dependency order, retaining the reason for each hit."""
    hits = {}
    for key, row in claims.items():
        reasons = [c for c in row["clauses"] if c in changes or c.split("#")[0] in changes]
        reasons.extend(d for d in row["requires"] if d in hits)
        if reasons or key in changes:
            hits[key] = reasons or [key]
    return hits


class Sections(HTMLParser):
    """Compare raw heading ranges. A nested ID selects its containing range."""

    def __init__(self, data, anchors):
        super().__init__()
        self.wanted = anchors
        self.found = {}
        self.starts = [0]
        self.lines = [0] + [m.end() for m in re.finditer("\n", data)]
        self.feed(data)
        self.close()
        self.starts.append(len(data))
        self.blocks = {k: data[self.starts[i]:self.starts[i + 1]] for k, i in self.found.items()}

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        # RFC Editor's HTML also uses <span class="h2"> for section headings.
        heading = (attrs.get("class") or "") if tag == "span" else tag
        if re.fullmatch("h[1-6]", heading):
            line, offset = self.getpos()
            self.starts.append(self.lines[line - 1] + offset)
        anchor = attrs.get("id")
        if anchor in self.wanted:
            require(anchor not in self.found, f"ambiguous anchor #{anchor}")
            self.found[anchor] = len(self.starts) - 1


def fetch(url):
    request = Request(url, headers={"Accept-Encoding": "gzip"})
    with urlopen(request, timeout=60) as response:
        raw = response.read()
        return gzip.decompress(raw) if response.headers.get("Content-Encoding") == "gzip" else raw


def pinned(pin):
    data = fetch(pin["url"])
    require(hashlib.sha256(data).hexdigest() == pin["sha256"], f"hash mismatch for {pin['url']}")
    return data.decode("utf-8")


def baseline(source, pin, claims, *, check_data=False):
    anchors = {c.split("#")[1] for row in claims.values() for c in row["clauses"]
               if c.startswith(source + "#")}
    data = pinned(pin)
    if source == "html" and check_data:
        sys.dont_write_bytecode = True
        import html_snapshot
        html_snapshot.check_data(data)
    blocks = Sections(data, anchors).blocks
    require(blocks.keys() == anchors, f"{source}: missing anchors {sorted(anchors - blocks.keys())}")
    return blocks


class SnapshotLink(HTMLParser):
    # Living pages and snapshots have different generated markup. Compare two
    # snapshots, using only the revision from the published same-origin link.
    revision = None

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if tag == "a" and attrs.get("id") == "commit-snapshot-link":
            match = re.fullmatch(r"/commit-snapshots/([0-9a-f]{40})/", attrs.get("href") or "")
            require(match, "unexpected WHATWG snapshot link")
            self.revision = match[1]


def latest_snapshot(current):
    page = fetch(current).decode("utf-8")
    parser = SnapshotLink()
    for i in range(0, len(page), 16384):
        parser.feed(page[i:i + 16384])
        if parser.revision:
            return f"{current}commit-snapshots/{parser.revision}/"
    raise ValueError(f"no snapshot link at {current}")


def compare(source, pin, claims, candidate):
    require(candidate or "current" in pin, "provide --candidate for a fixed edition")
    before = baseline(source, pin, claims)
    if candidate:
        location = str(candidate)
        data = candidate.read_bytes()
    else:
        location = latest_snapshot(pin["current"])
        if location == pin["url"]:
            return {"candidate": location, "candidate_sha256": pin["sha256"], "sections": {}, "review": {}}
        data = fetch(location)
    after = Sections(data.decode("utf-8"), before.keys()).blocks
    changes = {f"{source}#{k}": "changed" if k in after else "missing"
               for k in before if before[k] != after.get(k)}
    return {"candidate": location, "candidate_sha256": hashlib.sha256(data).hexdigest(),
            "sections": changes, "review": impact(claims, changes)}


def verify(sources, claims, suites):
    for name, pin in sources.items():
        blocks = baseline(name, pin, claims, check_data=True)
        print(f"{name}: hash and {len(blocks)} anchors checked")
    for name, pin in suites.items():
        if pin.get("format") == "wpt-tree":
            import html_tree_cases
            cases = [key for key, _ in html_tree_cases.records(pin, fetch)]
        else:
            cases = [t["description"] for t in json.loads(pinned(pin))["tests"]]
        for row in claims.values():
            for test in row["tests"]:
                if test["suite"] == name:
                    require(cases.count(test["case"]) == 1, f"missing or ambiguous case {test}")
        print(f"{name}: fixture hash and case references checked (not executed)")


def report(sources, claims, suites):
    # Never publish a cached success flag. This runs the same audit as tests/check.sh.
    subprocess.run(["bash", "tests/check.sh", "proofs"], cwd=ROOT, stdout=sys.stderr, check=True)
    return {
        "commit": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
        "dirty": bool(subprocess.check_output(["git", "status", "--porcelain"], cwd=ROOT)),
        "toolchain": (ROOT / "lean-toolchain").read_text().strip(),
        "sources": sources,
        "fixtures": suites,
        "claims": {key: {**row,
                         "audit": "axioms checked" if row["theorems"] else "no theorem",
                         "external": "not run" if row["tests"] else "no fixture"}
                   for key, row in claims.items()},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("check", help="validate local metadata only")
    commands.add_parser("report", help="run the Lean proof checks and write JSON to stdout")
    commands.add_parser("verify", help="download and check pinned sources and fixture references")
    commands.add_parser("impact", help="trace dependencies").add_argument("target")
    diff = commands.add_parser("diff", help="compare tracked sections online without changing pins")
    diff.add_argument("source")
    diff.add_argument("--candidate", type=Path, help="local HTML instead of the current standard")
    args = parser.parse_args()
    sources, claims, suites = load()
    if args.command == "check":
        print(f"{len(sources)} sources, {len(claims)} claims, {len(suites)} test suites")
    elif args.command == "verify":
        verify(sources, claims, suites)
    elif args.command == "report":
        print(json.dumps(report(sources, claims, suites), ensure_ascii=False, indent=2))
    elif args.command == "impact":
        known = set(sources) | set(claims) | {c for row in claims.values() for c in row["clauses"]}
        require(args.target in known, f"untracked target {args.target}")
        print(json.dumps(impact(claims, {args.target}), indent=2))
    elif args.command == "diff":
        source = args.source
        require(source in sources, f"unknown source {source}")
        print(json.dumps(compare(source, sources[source], claims, args.candidate), indent=2))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))
