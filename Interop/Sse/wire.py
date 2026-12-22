"""Independent producer check over Unicode scalar values, before recovery."""
import json
import sys

from abnf import ParseError, Rule, __version__

assert __version__ == "2.5.1"


class Stream(Rule):
    pass


# Adapted from WHATWG HTML §9.2.5. See THIRD_PARTY_NOTICES.md.
# A field's optional leading space is already part of the value alphabet.
Stream.load_grammar("""\
stream = [ %xFEFF ] *( *line eol )
line = ( ":" *item / 1*key [ ":" *item ] ) eol
key = %x00-09 / %x0B-0C / %x0E-39 / %x3B-10FFFF
item = %x00-09 / %x0B-0C / %x0E-10FFFF
eol = CRLF / CR / LF
""")


def valid(chunks):
    try:
        text = b"".join(map(bytes, chunks)).decode("utf-8")
        Stream("stream").parse_all(text)
    except (UnicodeDecodeError, ParseError):
        return False
    return True


for line in sys.stdin:
    print(json.dumps(valid(json.loads(line)["chunks"])))
