"""Render self-contained, deterministic charts for GitHub's README image viewer."""
from fractions import Fraction
from xml.sax.saxutils import escape

from inventory import STATES

LIMIT = 12
COLUMNS = ("spec", "impl", "interop")
SHORT_NAMES = {
    "ABNF string literals": "ABNF literals",
    "JSON Schema Core": "Schema Core",
    "JSON Schema Validation": "Schema Validation",
    "Relative JSON Pointer": "Relative Pointer",
    "Timestamps · FullDate": "FullDate",
}

STYLE = """
text { font: 14px -apple-system,BlinkMacSystemFont,"Segoe UI",sans-serif; fill:#1f2937 }
.heading { font-weight:600 }
.number { font-variant-numeric:tabular-nums }
.muted { fill:#536170 }
.panel { fill:#fff; stroke:#d1d9e0 }
.band { fill:#f6f8fa }
.track { fill:#e8edf2 }
.started { fill:#d78619 }
.spec { fill:#0969da }
.impl { fill:#8250df }
.interop { fill:#09816b }
@media (prefers-color-scheme:dark) {
 text { fill:#e6edf3 }
 .muted { fill:#a0aec0 }
 .panel { fill:#0d1117; stroke:#30363d }
 .band { fill:#161b22 }
 .track { fill:#293340 }
 .started { fill:#f1b654 }
 .spec { fill:#58a6ff }
 .impl { fill:#bc8cff }
 .interop { fill:#3dc9a3 }
}
"""


def featured(docs, results):
    def order(key):
        row = results[key]
        done, total = row["spec"]
        fraction = Fraction(done, total) if total and not row["pending"] else -1
        return -fraction, docs[key]["name"], key

    return sorted(docs, key=order)[:LIMIT]


def chart(docs, groups, results, ja=False, compact=False):
    keys = featured(docs, results)
    width, margin, top, step = (400, 14, 142, 43) if compact else (800, 22, 116, 34)
    height = top + step * len(keys) + 10
    title = "規格群の着手状況と文書別カバレッジ" if ja else "Milestones and coverage by document"
    out = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
           f'viewBox="0 0 {width} {height}" role="img">',
           f'<title>{title}</title>', f'<style>{STYLE}</style>',
           f'<rect class="panel" x=".5" y=".5" width="{width-1}" height="{height-1}" rx="12"/>']

    def label(x, y, value, css="heading", align="start"):
        out.append(f'<text x="{x}" y="{y}" class="{css}" text-anchor="{align}">{escape(value)}</text>')

    def bar(x, y, length, thickness, kind, pair):
        n, total = pair
        if not total:
            return
        for css, size in (("track", length), (kind, length*n/total)):
            if size:
                out.append(f'<rect class="{css}" x="{x}" y="{y}" width="{size:.4f}" '
                           f'height="{thickness}" rx="{thickness/2:g}"/>')

    for i, (group, name) in enumerate([("std", "Internet Standards"), ("whatwg", "WHATWG")]):
        members = groups[group]
        started = sum(k in results and results[k]["status"] != STATES[0] for k in members)
        x = margin if compact else margin + i*width//2
        y = 25+i*44 if compact else 33
        length = (width if compact else width//2) - 2*margin
        label(x, y, name)
        caption = "着手済み" if ja else "started"
        label(x+length, y, f"{started} / {len(members)} {caption}", "number muted", "end")
        bar(x, y+10, length, 6, "started", (started, len(members)))

    column = 72 if compact else 176
    out.append(f'<rect class="band" x="1" y="{top-36}" width="{width-2}" height="36"/>')
    label(margin, top-13, "文書" if ja else "Document")
    for j, kind in enumerate(COLUMNS):
        center = width-margin-(3-j)*column+column//2
        label(center, top-13, kind.capitalize(), "heading", "middle")

    for i, key in enumerate(keys):
        row = results[key]
        y = top + i*step
        if i % 2:
            out.append(f'<rect class="band" x="1" y="{y}" width="{width-2}" height="{step}"/>')
        name = docs[key]["name"]
        # Keep the publisher's full name and edition in the linked table.
        if compact:
            name = SHORT_NAMES.get(name, name)
        limit = 18 if compact else 27
        label(margin, y+(25 if compact else 22), name if len(name) <= limit else name[:limit-1]+"…", "")
        for j, kind in enumerate(COLUMNS):
            left = width-margin-(3-j)*column
            n, total = row[kind]
            if row["pending"] or not total:
                value = "?" if row["pending"] else "—"
            else:
                bar(left+9, y+(29 if compact else 14), 54 if compact else 96, 4 if compact else 7, kind, (n, total))
                value = f"{100*n/total:.1f}%" if n else "0%"
            label(left+(36 if compact else 164), y+22, value,
                  "number" if n and not row["pending"] else "number muted", "middle" if compact else "end")
    return "\n".join([*out, "</svg>", ""])
