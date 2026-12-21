"""Explore the bibliography separately from the Lean import graph. Python 3.10+."""

import argparse
import json
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from collections import deque
from pathlib import Path

SNAPSHOT = Path(__file__).resolve().parents[1] / "docs/standards/references.json"
API = "https://datatracker.ietf.org/api/v1/doc/relateddocument/"
INDEX = "https://www.rfc-editor.org/rfc/rfc-index.xml"
ROOTS = ("rfc8259", "core", "validation", "rpc")

# Editions are fixed here. In particular, JSON-RPC cites 4627, not 8259.
def seeds():
    def spec(title, url, **edges):
        return dict(title=title, url=url, **{k: v.split() for k, v in edges.items()})

    return {
        "rpc": spec("JSON-RPC 2.0 §§1–2", "https://www.jsonrpc.org/specification",
                    cites="rfc4627 rfc2119"),
        "core": spec("JSON Schema Core 2020-12 §15",
                     "https://json-schema.org/draft/2020-12/json-schema-core#section-15",
                     norm="rfc2119 rfc3986 rfc6839 rfc6901 rfc8259 ldp ecma262",
                     info="rfc6596 rfc7049 rfc7231 rfc8288 validation fragid hyper xml-names"),
        "validation": spec("JSON Schema Validation 2020-12 §11",
                           "https://json-schema.org/draft/2020-12/json-schema-validation#section-11",
                           norm="rfc2119 rfc1123 rfc2045 rfc2046 rfc2673 rfc3339 rfc3986 rfc3987 "
                                "rfc4122 rfc4291 rfc4648 rfc5321 rfc5890 rfc5891 rfc6570 rfc6531 "
                                "rfc6901 rfc8259 ecma262 relative core", info="rfc4329"),
        "relative": spec("Relative JSON Pointers -01 §11",
                         "https://datatracker.ietf.org/doc/html/draft-handrews-relative-json-pointer-01#section-11",
                         norm="rfc2119 rfc6901", info="rfc4627"),
        "ecma262": spec("ECMA-262, 11th edition", "https://262.ecma-international.org/11.0/"),
        "ecma404": spec("ECMA-404", "https://ecma-international.org/publications-and-standards/standards/ecma-404/"),
        "ieee754": spec("IEEE 754", "https://www.rfc-editor.org/rfc/rfc8259.html#section-6"),
        "unicode": spec("The Unicode Standard", "https://www.unicode.org/versions/latest/"),
        "ldp": spec("Linked Data Platform 1.0", "https://www.w3.org/TR/2015/REC-ldp-20150226/"),
    }


def get(url):
    with urllib.request.urlopen(url, timeout=60) as response:
        return response.read()


def catalog():
    root = ET.fromstring(get(INDEX))
    for tag in root.iter():
        tag.tag = tag.tag.split("}")[-1]
    docs = {}
    for entry in root:
        key = entry.findtext("doc-id", "").lower()
        if entry.tag == "rfc-entry":
            docs[key] = {"title": " ".join(entry.findtext("title", "").split())}
            for field in ("obsoleted-by", "updated-by"):
                xs = [t.text.lower() for t in entry.findall(field + "/doc-id")]
                if xs:
                    docs[key][field] = sorted(xs)
        elif entry.tag in ("std-entry", "bcp-entry", "fyi-entry"):
            docs[key] = {"series": sorted(t.text.lower() for t in entry.findall("is-also/doc-id"))}
    return docs


def relations(batch):
    query = urllib.parse.urlencode({"source__name__in": ",".join(batch), "limit": 500})
    url = API + "?" + query
    while url:
        page = json.loads(get(url))
        for item in page["objects"]:
            kind = item["relationship"].rstrip("/").split("/")[-1]
            if kind in ("refnorm", "refinfo"):
                src, dst = (item[k].rstrip("/").split("/")[-1] for k in ("source", "target"))
                yield src, kind[3:], dst
        more = page["meta"]["next"]
        url = urllib.parse.urljoin(API, more) if more else None


def targets(row):
    for k in ("norm", "cites", "series"):
        yield from row.get(k, [])


def update():
    docs = catalog()
    graph = seeds()
    pending = set(ROOTS) | {t for row in graph.values() for t in targets(row)}
    while todo := sorted(pending - graph.keys()):
        batch = todo[:24]
        print(f"{len(graph)} nodes, reading {', '.join(batch)}", flush=True)
        for key in batch:
            graph[key] = docs[key]
        if rfcs := [k for k in batch if k.startswith("rfc")]:
            for src, kind, dst in relations(rfcs):
                graph[src].setdefault(kind, []).append(dst)
        for key in batch:
            for kind in ("norm", "info"):
                if kind in graph[key]:
                    graph[key][kind] = sorted(set(graph[key][kind]))
            pending.update(targets(graph[key]))
    # RFC 8259 §14.1 also cites three standards outside the Datatracker.
    graph["rfc8259"]["norm"] += ["ecma404", "ieee754", "unicode"]
    return graph


def paths(graph, start):
    seen = {start: [start]}
    queue = deque([start])
    while queue:
        src = queue.popleft()
        for dst in targets(graph[src]):
            if dst not in seen:
                seen[dst] = [*seen[src], dst]
                queue.append(dst)
    return seen


def check(graph):
    for k, v in seeds().items():
        if graph[k] != v:
            raise ValueError(f"root references changed at {k}")
    for key, row in graph.items():
        for dst in targets(row):
            if dst not in graph:
                raise ValueError(f"missing target {key} → {dst}")
    covered = set()
    for root in ROOTS:
        reach = paths(graph, root)
        print(f"{root}: {len(reach)} nodes including root, max distance {max(map(len, reach.values())) - 1}")
        covered.update(reach)
    if covered != graph.keys():
        raise ValueError(f"unreachable nodes: {graph.keys() - covered}")
    print(f"{len(graph)} nodes, {sum(k.startswith('rfc') for k in graph)} RFCs, "
          f"{sum(len(list(targets(row))) for row in graph.values())} traversed edges")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("query", nargs="*", help="check (offline), update (online), or ROOT [TARGET]")
    args = parser.parse_args().query or ["check"]
    if args == ["update"]:
        graph = update()
        check(graph)
        SNAPSHOT.parent.mkdir(parents=True, exist_ok=True)
        rows = [f"  {json.dumps(k)}: {json.dumps(graph[k], ensure_ascii=False, sort_keys=True)}" for k in sorted(graph)]
        SNAPSHOT.write_text("{\n" + ",\n".join(rows) + "\n}\n")
        return
    graph = json.loads(SNAPSHOT.read_text())
    if args == ["check"]:
        check(graph)
        return
    src = args[0].lower()
    if src not in graph or len(args) > 2:
        parser.error("use check, update, or an ID such as validation, core, rpc or rfc8259")
    if len(args) == 1:
        print(json.dumps(graph[src], indent=2, ensure_ascii=False))
    else:
        path = paths(graph, src).get(args[1].lower())
        if not path:
            parser.error("no path via norm/cites/series in this snapshot")
        for i, key in enumerate(path):
            edge = ""
            if i:
                row = graph[path[i - 1]]
                edge = next(k for k in ("norm", "cites", "series") if key in row.get(k, [])) + " → "
            print(edge + key, graph[key].get("title", ""))


if __name__ == "__main__":
    main()
