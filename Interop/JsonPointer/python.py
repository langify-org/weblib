"""Compare the typed ABNF decoder with a separate reading of RFC 6901."""

import json
import re
import subprocess

from Interop.pbt import check


def pointer(rng):
    def key():
        alphabet = "a01/~京🌱\n\0\\\""
        return "".join(rng.choices(alphabet, k=rng.randrange(10)))

    path = [key() for _ in range(rng.randrange(6))]
    text = "".join("/" + k.replace("~", "~0").replace("/", "~1") for k in path)
    return rng.choice([text, text, "x" + text, text + "/~", text + "/~2", "/" + key()])


def compare_pointer(text):
    if text == "":
        keys = []
    elif not text.startswith("/") or re.search(r"~(?![01])", text):
        keys = None
    else:
        keys = [k.replace("~1", "/").replace("~0", "~") for k in text[1:].split("/")]
    data = subprocess.check_output([".lake/build/bin/pointerSuite"], input=json.dumps(text).encode(), timeout=10)
    return keys, json.loads(data)


if __name__ == "__main__":
    check("JSON Pointer keys (Python / Lean)", 128, pointer, compare_pointer)
