"""Project third-party parse trees. No HTTP grammar or expected values here."""
import json
import sys
from email import policy
from email.message import EmailMessage, Message
from email.parser import BytesParser
from urllib.request import parse_http_list

import h11
from h11._headers import get_comma_header

from abnf.grammars.rfc9110 import Rule
from abnf.parser import ParseError


def parse(name, text):
    try:
        return Rule(name).parse_all(text)
    except ParseError:
        return None


def occurrences(node, name):
    if node.name == name:
        yield node.value
    else:
        for child in node.children:
            yield from occurrences(child, name)


def events(node):
    if node.name == "comment":
        for child in node.children:
            yield from events(child)
    else:
        yield node.value


def observe(row):
    kind, raw = row["kind"], row["raw"]
    if kind in ("boundary", "compose", "preferred", "quoteStyle", "tokenPair"):
        return None
    if kind == "fields":
        conn = h11.Connection(h11.CLIENT)
        lines = "".join(f"{k}:{v}\r\n" for k, v in row["fields"])
        conn.receive_data(("HTTP/1.1 200 OK\r\n" + lines + "\r\n").encode("latin1"))
        headers = conn.next_event().headers
        return {
            "ordered": [[k.decode("latin1"), v.decode("latin1")]
                        for k, v in headers.raw_items()],
            "options": [x.decode("ascii") for x in get_comma_header(headers, b"connection")],
        }
    if kind == "quotedList":
        return parse_http_list(raw)
    if kind in ("lex", "comment", "quote", "quoted"):
        rules = ("token", "field-name", "field-value", "OWS", "BWS", "RWS",
                 "comment", "quoted-string")
        trees = {name: parse(name, raw) for name in rules}
        c, q = trees["comment"], trees["quoted-string"]
        return {
            **{name: tree is not None for name, tree in trees.items()},
            "events": list(events(c))[1:-1] if c else None,
            "fragments": [node.value for node in q.children[1:-1]] if q else None,
        }
    if kind == "parameters":
        tree = parse("parameters", raw)
        return list(occurrences(tree, "parameter")) if tree else None
    if kind == "list":
        tree = parse("Connection", raw)
        return list(occurrences(tree, "connection-option")) if tree else None
    if kind in ("date", "timeError", "pivot", "dateSyntax"):
        return parse("HTTP-date", raw) is not None
    tree = parse("Content-Type", raw)
    out = {"entries": list(occurrences(tree, "parameter")) if tree else None}
    if kind == "media":
        msg = Message()
        msg["Content-Type"] = raw
        out["charset"] = msg.get_content_charset()
        modern = EmailMessage()
        modern["Content-Type"] = raw
        out["declaredCharset"] = modern["Content-Type"].params.get("charset")
    if kind == "partFields":
        text = "Content-Type: " + raw + "\r\n\r\n" + row["body"]
        msg = BytesParser(policy=policy.default).parsebytes(text.encode("latin1"))
        if not msg.is_multipart() or msg.defects:
            raise ValueError(f"multipart parser reported {msg.defects}")
        return [
            {"fields": [[k, str(v)] for k, v in part.items()],
             "default": part.get_content_type()}
            for part in msg.iter_parts()
        ]
    if kind in ("multipart", "padded", "lfOnly"):
        text = "Content-Type: " + raw + "\r\n\r\n" + row["body"]
        msg = BytesParser().parsebytes(text.encode("latin1"))
        if not msg.is_multipart() or msg.defects:
            raise ValueError(f"multipart parser reported {msg.defects}")
        out["boundary"] = msg.get_boundary()
        out["payloads"] = [
            part.get_payload(decode=True).decode("latin1") for part in msg.get_payload()
        ]
    return out


for line in sys.stdin:
    print(json.dumps(observe(json.loads(line)), ensure_ascii=True))
