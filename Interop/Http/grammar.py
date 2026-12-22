"""Ask the third-party RFC 9110 grammar about complete input strings."""
import json
import sys

from abnf.grammars.rfc9110 import Rule
from abnf.parser import ParseError


def accepts(rule, text):
    try:
        Rule(rule).parse_all(text)
    except ParseError:
        return False
    return True


for line in sys.stdin:
    row = json.loads(line)
    print(json.dumps([accepts(rule, row[key]) for rule, key in [
        ("field-name", "name"), ("field-value", "raw"),
        ("OWS", "ws"), ("RWS", "ws"), ("BWS", "ws"),
        ("quoted-string", "quoted"), ("comment", "comment"),
        ("parameters", "suffix"), ("Content-Type", "media"), ("media-type", "other"),
    ]]))
