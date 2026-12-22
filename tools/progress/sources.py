"""Source acquisition is separate from offline validation and reporting."""
import gzip
import hashlib
import json
import re
import time
from datetime import datetime, timezone
from html import unescape
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import urlsplit
from urllib.request import Request, urlopen
from xml.etree import ElementTree

ROOT = Path(__file__).resolve().parents[2]
STANDARDS = ROOT / "standards"
INDEXES = {
    "rfc": "https://www.rfc-editor.org/rfc-index.xml",
    "whatwg": "https://spec.whatwg.org/",
    "css": "https://www.w3.org/TR/css-2024/",
    "unicode": "https://www.unicode.org/versions/Unicode17.0.0/",
}
WGS = ["httpbis", "httpapi", "quic", "cbor", "json", "jsonbis", "jsonpath"]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(path):
    def unique(pairs):
        require(len(dict(pairs)) == len(pairs), f"{path}: duplicate JSON key")
        return dict(pairs)

    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def fetch(url):
    require(urlsplit(url).scheme == "https", f"expected HTTPS: {url}")
    for attempt in range(3):
        try:
            headers = {"User-Agent": "Weblib/1.0", "Accept-Encoding": "gzip"}
            with urlopen(Request(url, headers=headers), timeout=45) as response:
                data = response.read()
                return gzip.decompress(data) if response.headers.get("Content-Encoding") == "gzip" else data
        except OSError:
            if attempt == 2:
                raise
            time.sleep(2 ** attempt)


class Anchors(HTMLParser):
    def __init__(self, text, mode, excerpts=None):
        super().__init__()
        self.mode = mode
        self.ids = []
        self.excerpts = {key: [] for key in excerpts or {}}
        self.heading = self.block = None
        self.feed(text)
        self.close()

    def handle_starttag(self, tag, attrs):
        anchor = dict(attrs).get("id")
        if self.excerpts:
            if re.fullmatch("h[1-6]", tag):
                self.heading = anchor
            if tag == "pre" and self.heading in self.excerpts:
                self.block = []
        if not anchor:
            return
        if self.mode == "numbered":
            if re.fullmatch(r"(?:section-\d+|appendix-[A-Z])(?:\.\d+)*", anchor):
                self.ids.append(anchor)
        elif self.mode == "headings" and re.fullmatch("h[1-6]", tag):
            self.ids.append(anchor)

    def handle_data(self, data):
        if self.block is not None:
            self.block.append(data)

    def handle_endtag(self, tag):
        if tag == "pre" and self.block is not None:
            self.excerpts[self.heading].append("".join(self.block).replace("\r\n", "\n").strip("\n"))
            self.block = None


def anchors(data, mode, excerpts=None):
    text = data.decode("utf-8")
    if mode == "draft":
        ids = ["section-" + n for n in re.findall(r"^(\d+(?:\.\d+)*)\. +\S", text, re.M)]
    else:
        parser = Anchors(text, mode, excerpts)
        ids = parser.ids
        for section, file in (excerpts or {}).items():
            expected = (ROOT / file).read_text(encoding="utf-8").strip("\n")
            require(expected and expected in parser.excerpts[section],
                    f"{file}: excerpt differs from the source at #{section}")
    require(ids and len(ids) == len(set(ids)), f"{mode}: empty or ambiguous section list")
    return ids


def outline_hash(ids):
    return digest("\n".join(sorted(ids)).encode())


def scaffold(name, edition, url, mode):
    data = fetch(url)
    ids = anchors(data, mode)
    return {"name": name, "edition": edition, "url": url, "format": mode,
            "rights": {"terms": "", "use": "", "notice": None},
            "sha256": digest(data), "outline": outline_hash(ids),
            "sections": {key: {"pending": "Classify this section"} for key in ids},
            "operations": {}}


def section_ids(doc):
    return set(doc["sections"]) | set(doc.get("pendingSections", []))


def verify(key, doc):
    data = fetch(doc["url"])
    ids = anchors(data, doc["format"], doc.get("excerpts"))
    missing = section_ids(doc) - set(ids)
    added = set(ids) - section_ids(doc)
    require(not missing and not added, f"{key}: removed {sorted(missing)}, new {sorted(added)}")
    require(digest(data) == doc["sha256"], f"{key}: content changed, review before adopting")
    print(f"{key}: SHA-256 and {len(ids)} sections verified")
    for name, ref in doc.get("sourceRefs", {}).items():
        data = fetch(ref["url"])
        missing = set(ref["sections"]) - set(anchors(data, ref["format"]))
        require(not missing, f"{key}: {name} missing referenced sections {sorted(missing)}")
        require(digest(data) == ref["sha256"], f"{key}: {name} reference content changed")
        print(f"{key} → {name}: SHA-256 and {len(ref['sections'])} referenced sections verified")


def rfc_targets(xml):
    targets = {}
    for row in ElementTree.fromstring(xml).findall("{*}rfc-entry"):
        status = row.findtext("{*}current-status")
        wg = row.findtext("{*}wg_acronym")
        if row.find("{*}obsoleted-by") is not None:
            continue
        groups = ["std"] if status == "INTERNET STANDARD" else []
        if wg in WGS and status in ("INTERNET STANDARD", "DRAFT STANDARD", "PROPOSED STANDARD"):
            groups.append(wg)
        if groups:
            key = row.findtext("{*}doc-id").lower()
            require(key not in targets, f"duplicate {key}")
            targets[key] = dict(title=row.findtext("{*}title"),
                                url=f"https://www.rfc-editor.org/rfc/{key}.html", groups=groups)
    return targets


def build_catalog(inputs):
    targets = rfc_targets(inputs["rfc"])

    def add(key, title, url, group):
        require(key not in targets, f"duplicate {key}")
        title = " ".join(unescape(re.sub("<[^>]+>", "", title)).split())
        targets[key] = dict(title=title, url=url, groups=[group])

    whatwg = inputs["whatwg"].decode()
    css = inputs["css"].decode().split('id="css-official"', 1)[-1].split("<h3", 1)[0]
    for group, text in [("whatwg", whatwg), ("css", css)]:
        links = re.findall(r'<dt>\s*<a href="([^"]+)">(.+?)</a>', text)
        require(links and len(links) == text.count("<dt>"), f"{group}: review index markup")
        for url, title in links:
            key = urlsplit(url).hostname.split(".")[0] if group == "whatwg" else url.split("/")[-2].lower()
            add(f"{group}-{key}", title, url, group)

    annexes = re.findall(r'<a href="([^"]+)#Modifications">UAX\s+#(\d+)</a><br>(.*?)</td>',
                         inputs["unicode"].decode(), re.S)
    require(annexes, "review Unicode annex index")
    for url, n, title in annexes:
        add("uax" + n, f"UAX #{n} · {title}", url, "uax")
    return targets


def refresh():
    inputs = {key: fetch(url) for key, url in INDEXES.items()}
    targets = build_catalog(inputs)
    date = datetime.now(timezone.utc).date().isoformat()
    snapshots = {key: dict(url=INDEXES[key], sha256=digest(data)) for key, data in inputs.items()}
    rows = [f'    "{key}": {json.dumps(row, ensure_ascii=False)}' for key, row in targets.items()]
    header = json.dumps(dict(retrieved=date, indexes=snapshots), indent=2)
    (STANDARDS / "catalog.json").write_text(
        header[:-2] + ',\n  "targets": {\n' + ",\n".join(rows) + '\n  }\n}\n')
