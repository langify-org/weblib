"""Pinned Web Platform Tests tree-construction records, including fragment contexts."""

import hashlib
import os
from pathlib import Path
import re


def cases(source):
    # Preserve literal CR, NUL, empty input, and newlines inside text nodes.
    # Only LF delimiters and the single blank line between tests are structural.
    rows = re.split(r"(?m)(?=^#(?:description|data)$)", source.removesuffix("\n"))
    for row in rows:
        if not row.startswith("#data\n"):
            continue
        sections = re.split(
            r"(?m)^#(data|errors|new-errors|script-on|script-off|document-fragment|document)(?:\n|\Z)", row)
        fields = dict(zip(sections[1::2], (s.removesuffix("\n") for s in sections[2::2]), strict=True))
        if (not {"data", "errors", "document"} <= fields.keys() or
                len(fields) != len(sections) // 2 or
                {"script-on", "script-off"} <= fields.keys() or
                fields.get("document-fragment") == ""):
            raise ValueError("invalid tree test sections")
        yield (fields["data"], fields.get("document-fragment"),
               "script-on" in fields, "script-off" in fields, fields["document"].removesuffix("\n"))


def records(pin, fetch):
    directory = os.getenv("WEBLIB_HTML_TREES")
    for name, digest in pin["files"].items():
        data = (Path(directory) / name).read_bytes() if directory else fetch(pin["base"] + name)
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f"{name}: tree fixture hash mismatch")
        source = data.decode("utf-8")
        tests = list(cases(source))
        if not tests or len(tests) != len(re.findall(r"(?m)^#data$", source)):
            raise ValueError(f"{name}: incomplete tree fixture")
        for index, test in enumerate(tests, start=1):
            yield f"{name}#{index}", test
