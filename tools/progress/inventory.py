"""Check human-reviewed scope against pins, Lean's environment and executed suites."""
import re
from collections import deque
from datetime import date
from typing import NamedTuple
from urllib.parse import urlsplit

from sources import ROOT, STANDARDS, INDEXES, WGS, outline_hash, read, require, section_ids

GROUPS = {
    "std": "Internet Standards (STD)",
    "httpbis": "HTTP · httpbis",
    "httpapi": "HTTP APIs · httpapi",
    "quic": "QUIC",
    "cbor": "CBOR",
    "json": "JSON · json",
    "jsonbis": "JSON · jsonbis",
    "jsonpath": "JSONPath",
    "whatwg": "WHATWG · Living Standards",
    "css": "W3C · CSS Snapshot 2024 §2.1",
    "w3c": "W3C · SVG, WebAssembly, WCAG",
    "ecma": "Ecma · ECMA-262 & ECMA-402",
    "unicode": "Unicode 17 · Core",
    "uax": "Unicode 17 · Standard Annexes",
    "formats": "Dates, UUID & pointers",
    "schema": "JSON Schema 2020-12",
    "rpc": "JSON-RPC 2.0",
    "apis": "OpenAPI & GraphQL",
    "identity": "Authentication, authorization & sessions",
}
INDEX_GROUPS = {"std", *WGS, "whatwg", "css", "uax"}
CLASSIFICATIONS = {"info", "exclude", "pending"}
STATES = ["Not Started", "In Progress", "Formalized", "Interop Tested"]


def label(text):
    return isinstance(text, str) and bool(text.strip()) and "\n" not in text


def identifier(key):
    return label(key) and re.fullmatch("[a-z][a-zA-Z0-9-]*", key)


def https(url):
    if not label(url):
        return False
    parsed = urlsplit(url)
    return parsed.scheme == "https" and parsed.hostname and not parsed.fragment and not re.search(r"[\s()]", url)


def names(values):
    return isinstance(values, list) and all(map(label, values)) and len(values) == len(set(values))


def pin(data, key):
    require(https(data["url"]) and isinstance(data["sha256"], str)
            and re.fullmatch("[a-f0-9]{64}", data["sha256"]), f"{key}: invalid pin")


def check_source(key, source):
    pin(source, key)
    require(source["format"] in {"headings", "numbered", "draft"}, f"{key}: unknown source format")
    if key.startswith("whatwg-"):
        host = re.escape(key.removeprefix("whatwg-") + ".spec.whatwg.org")
        require(re.fullmatch(rf"https://{host}/commit-snapshots/[0-9a-f]{{40}}/", source["url"]),
                f"{key}: pin a WHATWG snapshot from the same standard")
    if re.fullmatch(r"rfc\d+", key):
        require(source["url"] == f"https://www.rfc-editor.org/rfc/{key}.html", f"{key}: wrong RFC")


def target_lists(indexed, selected, collections):
    """Each ID has one source. Curated lists can also refer to indexed IDs."""
    require(not selected.keys() & indexed.keys(), "duplicate milestone target")
    targets = indexed | selected
    groups = {group: [] for group in GROUPS}
    by_url = {}
    for key, target in targets.items():
        url = target["url"]
        require(identifier(key) and label(target["title"]) and https(url), f"{key}: invalid target")
        require(url not in by_url, f"{key}: duplicate target URL, reuse {by_url.get(url)}")
        by_url[url] = key
        if key in selected:
            require("groups" not in target, f"{key}: put memberships in collections.json")
            continue
        memberships = target["groups"]
        require(names(memberships) and memberships and set(memberships) <= INDEX_GROUPS,
                f"{key}: invalid index groups")
        for group in memberships:
            groups[group].append(key)
    for group, keys in collections.items():
        require(group in GROUPS and group not in INDEX_GROUPS, f"{group}: invalid curated collection")
        require(names(keys) and keys, f"{group}: empty or duplicate members")
        unknown = set(keys) - targets.keys()
        require(not unknown, f"{group}: unknown targets {unknown}")
        groups[group] = keys
    missing = selected.keys() - set().union(*collections.values())
    require(not missing, f"selected targets without a collection: {missing}")
    return targets, groups


def load():
    catalog = read(STANDARDS / "catalog.json")
    date.fromisoformat(catalog["retrieved"])
    require(catalog["indexes"].keys() == INDEXES.keys(), "missing catalog index")
    for key, index in catalog["indexes"].items():
        pin(index, key)
        require(index["url"] == INDEXES[key], f"{key}: wrong index")
    targets, groups = target_lists(catalog["targets"], read(STANDARDS / "selected.json"),
                                   read(STANDARDS / "collections.json"))
    empty = [group for group, members in groups.items() if not members]
    require(not empty, f"empty groups: {empty}")
    docs = {p.stem: read(p) for p in sorted((STANDARDS / "inventory").glob("*.json"))}
    require(docs and docs.keys() <= targets.keys(), f"check inventory targets: {docs.keys() - targets.keys()}")
    notices = (ROOT / "THIRD_PARTY_NOTICES.md").read_text(encoding="utf-8")
    references = {}
    for key, doc in docs.items():
        validate(key, doc, docs, targets)
        for name, ref in doc.get("sourceRefs", {}).items():
            edition = ref["url"], ref["sha256"], ref["format"]
            require(references.setdefault(name, edition) == edition, f"{name}: conflicting reference editions")
        check_notice(key, doc["rights"]["notice"], notices)
    # A module family can serve several standards. Owning it does not earn
    # coverage. New families and suites must have an inventory entry.
    families = {p.relative_to(ROOT / root).parts[0].removesuffix(".lean")
                for root in ("Spec", "Impl") for p in (ROOT / root).rglob("*.lean")}
    owners = {name for doc in docs.values() for name in doc["modules"]}
    require(families == owners, f"check module ownership: {families ^ owners}")
    suites = {p.parent.name for p in (ROOT / "Interop").glob("*/check.sh")}
    comparisons = {suite for doc in docs.values() for suite in doc["comparisons"]}
    require(suites == comparisons, f"check suite ownership: {suites ^ comparisons}")
    return catalog, targets, groups, docs


def dependent_paths(docs, root):
    """One shortest path per consumer, including through cyclic inventory dependencies."""
    users = {key: [] for key in docs}
    for key in sorted(docs):
        for dependency in [*docs[key]["uses"], *docs[key].get("sourceRefs", {})]:
            users.setdefault(dependency, []).append(key)
    require(root in users, f"no inventory or tracked reference for {root}")
    seen = {root}
    pending = deque([(root,)])
    while pending:
        path = pending.popleft()
        for key in users[path[-1]]:
            if key not in seen:
                seen.add(key)
                yield (*path, key)
                pending.append((*path, key))


def requirements(doc, ids=None):
    sections = doc["sections"]
    if ids is None:
        ids = sections
    return {name: row for section in ids for name, row in sections[section].items()
            if name not in CLASSIFICATIONS}


def check_notice(key, notice, text):
    if notice is None:
        return
    headings = [h.lower().replace(" ", "-") for h in re.findall(r"^## ([A-Za-z0-9 -]+)$", text, re.M)]
    require(label(notice) and headings.count(notice) == 1, f"{key}: missing or ambiguous third-party notice")


def validate(key, doc, docs, targets=None):
    required = {"name", "edition", "url", "rights", "format", "sha256", "outline",
                "modules", "uses", "comparisons", "sections", "operations"}
    require(set(doc) - {"pendingSections", "scopes", "sourceRefs", "excerpts"} == required,
            f"{key}: invalid document fields")
    check_source(key, doc)
    rights = doc["rights"]
    require(isinstance(rights, dict) and set(rights) == {"terms", "use", "notice"}
            and label(rights["terms"]) and label(rights["use"]), f"{key}: record source terms and use")
    require(label(doc["name"]) and label(doc["edition"]), f"{key}: missing name or edition")
    require(names(doc["modules"]), f"{key}: invalid module names")
    require(names(doc["uses"]) and set(doc["uses"]) <= docs.keys() - {key}, f"{key}: unknown dependency")
    refs = doc.get("sourceRefs", {})
    require(isinstance(refs, dict), f"{key}: invalid source references")
    for name, ref in refs.items():
        require(name in (targets or {}) and name not in docs and name != key,
                f"{key}: reference must be a target without an inventory, use 'uses' for inventories")
        require(isinstance(ref, dict) and set(ref) == {"url", "sha256", "format", "sections"}
                and names(ref["sections"]) and ref["sections"]
                and not any(re.search(r"\s", i) for i in ref["sections"]), f"{key}: invalid reference {name}")
        check_source(name, ref)
    for suite, scope in doc["comparisons"].items():
        require(re.fullmatch("[A-Za-z0-9-]+", suite) and (ROOT / "Interop" / suite / "check.sh").is_file()
                and label(scope), f"{key}: unknown or unexplained comparison {suite}")
    sections = doc["sections"]
    excerpts = doc.get("excerpts", {})
    require(isinstance(excerpts, dict) and excerpts.keys() <= sections.keys(),
            f"{key}: unknown excerpt section")
    for section, file in excerpts.items():
        match = label(file) and re.fullmatch(r"Interop/([A-Za-z0-9-]+)/[A-Za-z0-9_.-]+", file)
        require(doc["format"] == "headings" and match and match[1] in doc["comparisons"]
                and (ROOT / file).is_file() and (ROOT / file).resolve().is_relative_to(ROOT / "Interop" / match[1]),
                f"{key}#{section}: expected an excerpt in the declared Interop suite")
    pending = doc.get("pendingSections", [])
    require(names(pending) and not set(pending) & sections.keys()
            and not any(re.search(r"\s", name) for name in pending), f"{key}: invalid pending sections")
    require(sections and doc["outline"] == outline_hash(section_ids(doc)), f"{key}: source section list changed")
    scopes = doc.get("scopes", {})
    require(isinstance(scopes, dict), f"{key}: invalid scopes")
    for name, ids in scopes.items():
        require(label(name) and names(ids) and ids and set(ids) <= sections.keys(),
                f"{key}: invalid section scope {name}")
    seen = set()
    for section, rows in sections.items():
        where = f"{key}#{section}"
        require(label(section) and not re.search(r"\s", section) and isinstance(rows, dict) and rows,
                f"{where}: empty or invalid section")
        if rows.keys() & CLASSIFICATIONS:
            require(len(rows) == 1 and label(next(iter(rows.values()))), f"{where}: give a single reason")
            continue
        for name, row in rows.items():
            ref = f"{where}/{name}"
            require(identifier(name) and name not in seen, f"{ref}: duplicate or invalid requirement")
            seen.add(name)
            require(set(row) <= {"text", "spec", "gap", "internal", "pbt"} and label(row.get("text")),
                    f"{ref}: expected a requirement")
            for field in ("spec", "pbt"):
                if field in row:
                    require(names(row[field]) and row[field], f"{ref}: empty or duplicate {field}")
            if "gap" in row:
                require("spec" in row and label(row["gap"]), f"{ref}: explain partial evidence")
            if "internal" in row:
                require("pbt" not in row and label(row["internal"]), f"{ref}: explain exclusion from PBT")
            for test in row.get("pbt", []):
                suite, _, observation = test.partition(".")
                require(suite in doc["comparisons"] and identifier(observation), f"{ref}: unknown test {test}")
    for name, op in doc["operations"].items():
        ref = f"{key}/{name}"
        fields = set(op) - {"text", "requirements"}
        require(identifier(name) and label(op["text"]) and names(op["requirements"])
                and op["requirements"] and set(op["requirements"]) <= seen, f"{ref}: unknown requirement")
        require(fields in (set(), {"candidate"}, {"function", "contract", "proof"})
                and all(label(op[k]) for k in fields), f"{ref}: incomplete operation evidence")


def check_evidence(key, doc, symbols):
    def resolve(name, kind=None):
        symbol = symbols.get(name)
        require(symbol and (kind is None or symbol["theorem"] == (kind == "theorem")),
                f"{key}: missing Lean {kind or 'declaration'} {name}")
        if kind == "contract":
            require(symbol["file"].startswith("Spec/"), f"{key}: contract outside Spec: {name}")
        return symbol

    rules = requirements(doc)
    for name, row in rules.items():
        if "spec" in row:
            evidence = [resolve(n) for n in row["spec"]]
            require(all(d["file"].startswith("Spec/") for d in evidence) and any(not d["theorem"] for d in evidence),
                    f"{key}/{name}: include a definition and use only Spec evidence")
    for name, op in doc["operations"].items():
        if "candidate" in op:
            resolve(op["candidate"], "function")
        if "proof" not in op:
            continue
        proof = resolve(op["proof"], "theorem")
        fn, contract = op["function"], op["contract"]
        resolve(contract, "contract")
        require(any(contract in rules[rid].get("spec", []) for rid in op["requirements"]),
                f"{key}/{name}: contract {contract} is not linked to a listed requirement")
        # Lean's built-in UTF-8 operations are named directly in audited theorem types.
        if fn not in {"String.toUTF8", "String.fromUTF8?", "ByteArray.validateUTF8"}:
            resolve(fn, "function")
        require(fn != contract and {fn, contract} <= set(proof["typeRefs"]),
                f"{key}/{name}: theorem type must mention both {fn} and {contract}")


class Observation(NamedTuple):
    count: int
    kinds: frozenset[str]


def hits_by_test(observations):
    hits = {}
    suites = set()
    for row in observations:
        suite = row["suite"]
        n = row["samples"]
        peers = row.get("peers")
        require(re.fullmatch("[A-Za-z0-9-]+", suite) and suite not in suites and label(row["node"])
                and type(n) is int and n > 0 and isinstance(peers, list) and peers,
                f"invalid or duplicate run for {suite}")
        suites.add(suite)
        for peer in peers:
            kinds = frozenset(peer) - {"hits"}
            require(kinds and kinds <= {"implementation", "model"} and all(label(peer[k]) for k in kinds),
                    f"{suite}: name the implementation or independent model for each observation")
            counts = peer.get("hits")
            require(isinstance(counts, dict) and counts, f"{suite}: missing observations")
            for name, hit in counts.items():
                test = f"{suite}.{name}"
                require(identifier(name) and test not in hits, f"{test}: invalid or duplicate observation")
                require(type(hit) is int and 0 <= hit <= n, f"{test}: invalid sample count")
                hits[test] = Observation(hit, kinds)
    return hits


def measure(key, doc, symbols, hits):
    check_evidence(key, doc, symbols)

    def counts(ids, remaining=0):
        rules = requirements(doc, ids)
        # A cross-section operation is included in every relevant scope.
        ops = {n: op for n, op in doc["operations"].items() if rules.keys() & set(op["requirements"])}
        pending = remaining + sum("pending" in doc["sections"][i] for i in ids)
        return score(key, rules, ops, pending, hits)

    result = counts(doc["sections"], len(doc.get("pendingSections", [])))
    if doc.get("scopes"):
        result["scopes"] = {name: counts(ids) for name, ids in doc["scopes"].items()}
    return result


def score(key, rules, ops, pending, hits):
    spec = sum("spec" in r and "gap" not in r for r in rules.values())
    partial = sum("gap" in r for r in rules.values())
    proved = sum("proof" in op for op in ops.values())
    comparable = sum("internal" not in row for row in rules.values())
    by_peer = dict(implementation=0, model=0, combined=0)
    for name, row in rules.items():
        tests = row.get("pbt", [])
        require(set(tests) <= hits.keys(), f"{key}/{name}: observations missing: {set(tests) - hits.keys()}")
        if tests and all(hits[t].count > 0 for t in tests):
            kinds = set().union(*(hits[t].kinds for t in tests))
            by_peer["combined" if len(kinds) > 1 else kinds.pop()] += 1
    covered = sum(by_peer.values())
    state = 1 if spec or partial or proved or covered else 0
    if not pending and spec == len(rules) and spec:
        state = 2
        if proved == len(ops) and proved and covered == comparable and covered:
            state = 3
    return dict(status=STATES[state], pending=pending, partial=partial, spec=[spec, len(rules)],
                impl=[proved, len(ops)], interop=[covered, comparable], byPeer=by_peer)
