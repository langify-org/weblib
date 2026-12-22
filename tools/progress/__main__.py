"""Measure the checked-out Weblib tree. No live standards are fetched by check or write."""
import argparse
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

from inventory import dependent_paths, hits_by_test, load, requirements
from report import REPORT, cell, generate, peer_counts, ratio
from sources import ROOT, read, refresh, require, scaffold, verify


def collect(path):
    env = dict(os.environ, WEBLIB_EVIDENCE=str(path / "lean.json"),
               WEBLIB_OBSERVATIONS=str(path / "observations.jsonl"), WEBLIB_SEED="20261221")
    for mode in ("proofs", "interop"):
        result = subprocess.run(["lake", "test", "--", mode], cwd=ROOT, env=env, text=True,
                                stdout=subprocess.PIPE)
        print(result.stdout, file=sys.stderr)
        result.check_returncode()
    (path / "suites.md").write_text(result.stdout)


def build(path):
    catalog, targets, groups, docs = load()
    symbols = read(path / "lean.json")
    suites = (path / "suites.md").read_text()
    # Lake can prefix the table with a build log on a clean checkout.
    header = "| Comparison | Result | Scope |"
    require(suites.count(header) == 1, "expected one suite report")
    suites = suites[suites.index(header):]
    expected = len(list((ROOT / "Interop").glob("*/check.sh")))
    require(expected and suites.strip().endswith(f"Interop suites: {expected} passed, 0 skipped, 0 failed"),
            "incomplete comparison run, use nix develop")
    observations = [json.loads(s) for s in (path / "observations.jsonl").read_text().splitlines()]
    hits = hits_by_test(observations)
    return generate(catalog, targets, groups, docs, symbols, hits, suites, observations)


def publish(files, write):
    changed = []
    for file, content in files.items():
        path = ROOT / file
        if not path.is_file() or path.read_text() != content:
            changed.append(str(file))
            if write:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(content)
    for old in (ROOT / REPORT).iterdir():
        if old.suffix in (".md", ".svg", ".json") and old.relative_to(ROOT) not in files:
            raise ValueError(f"untracked report {old}, check for a removed inventory")
    if changed:
        print("Changed: " + ", ".join(changed))
        require(write, "stale reports, run nix develop -c python3 tools/progress write")
    print(f"Checked {len(files)} files")


def find(target):
    _, _, _, docs = load()
    found = False
    for key, doc in docs.items():
        for section, rows in doc["sections"].items():
            for name, row in rows.items():
                if not isinstance(row, dict):
                    continue
                ops = [op for op in doc["operations"].values() if name in op["requirements"]]
                refs = [v for op in ops for k, v in op.items() if k in ("function", "contract", "proof", "candidate")]
                if target in [key, f"{key}/{name}", *row.get("spec", []), *row.get("pbt", []), *refs]:
                    print(f"{key}/{name}  {section}  {row['text']}  {REPORT}/{key}.md#req-{name}")
                    found = True
    require(found, f"no tracked requirement for {target}")


def summary(before):
    def rows(path):
        result = {}
        for key, entry in read(path).items():
            result[key] = entry
            for title, scope in entry.get("scopes", {}).items():
                result[f"{key} ↳ {cell(title)}"] = scope
        return result

    current = rows(ROOT / REPORT / "summary.json")
    old = rows(before) if before else {}
    print("## Weblib coverage\n\n"
          "Indented scopes are included in their document. Pending sections keep fractions unknown.\n\n"
          "| Document or scope | Stage | Pending sections | Spec | Impl | Interop | Implementation only / model only / both |\n"
          "| --- | --- | ---: | ---: | ---: | ---: | ---: |")
    for k in sorted(current.keys() | old.keys()):
        if k not in current:
            print(f"| {k} | Removed | — | — | — | — | — |")
            continue
        now, prev = current[k], old.get(k)
        def change(field):
            def value(r):
                return "?" if r["pending"] else ratio(r[field])
            if prev and value(prev) != value(now):
                return value(prev) + " → " + value(now)
            return value(now)
        print(f"| {k} | {now['status']} | {now['pending']:,} | {change('spec')} | {change('impl')} "
              f"| {change('interop')} | {peer_counts(now)} |")
    if not before:
        print("\nFirst report. No comparison baseline.")
    comparisons = (ROOT / REPORT / "comparisons.md").read_text()
    if os.environ.get("GITHUB_SHA") and os.environ.get("GITHUB_REPOSITORY"):
        server = os.environ.get("GITHUB_SERVER_URL", "https://github.com")
        base = f"{server}/{os.environ['GITHUB_REPOSITORY']}/tree/{os.environ['GITHUB_SHA']}/"
        comparisons = comparisons.replace("](../../", f"]({base}")
    print("\n" + comparisons)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    cmds = parser.add_subparsers(dest="mode", required=True)
    cmds.add_parser("lint", help="check local inventory structure")
    cmds.add_parser("verify", help="verify source hashes and section IDs online")
    cmds.add_parser("refresh", help="fetch new target lists and replace the catalog")
    cmds.add_parser("find", help="look up a declaration, test, document or document/requirement").add_argument("target")
    cmds.add_parser("dependents", help="list direct and indirect inventory consumers").add_argument("document")
    init = cmds.add_parser("scaffold", help="extract a pinned outline to stdout for classification")
    init.add_argument("name")
    init.add_argument("edition")
    init.add_argument("url")
    init.add_argument("format", choices=["numbered", "headings", "draft"])
    check = cmds.add_parser("check", help="audit proofs, run suites and compare generated files")
    check.add_argument("--nix-evidence", type=Path, help="reuse the Nix package’s proof and suite outputs")
    cmds.add_parser("write", help="audit proofs, run suites and update generated files")
    cmds.add_parser("summary", help="CI Markdown report").add_argument("--before", type=Path)
    args = parser.parse_args()
    if args.mode == "refresh":
        refresh()
    elif args.mode == "scaffold":
        doc = scaffold(args.name, args.edition, args.url, args.format)
        print(json.dumps(dict(**doc, modules=[], uses=[], comparisons={}), ensure_ascii=False, indent=2))
    elif args.mode == "find":
        find(args.target)
    elif args.mode == "dependents":
        _, _, _, docs = load()
        for path in dependent_paths(docs, args.document):
            print(" → ".join(path), f" {REPORT}/{path[-1]}.md")
    elif args.mode == "summary":
        summary(args.before)
    elif args.mode in ("lint", "verify"):
        _, targets, _, docs = load()
        print(f"{len(targets)} targets, {len(docs)} inventories, "
              f"{sum(len(requirements(d)) for d in docs.values())} requirements")
        if args.mode == "verify":
            for k, doc in docs.items():
                verify(k, doc)
    elif args.mode == "check" and args.nix_evidence:
        publish(build(args.nix_evidence), False)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)
            collect(path)
            publish(build(path), args.mode == "write")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, TypeError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))
