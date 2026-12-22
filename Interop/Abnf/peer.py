"""Read exactly the supplied line endings. Isolate each generated grammar."""
import json
import sys

from abnf import ParseError, Rule, __version__
from abnf.grammars import rfc5234
from abnf.parser import ABNFGrammarRule

assert __version__ == "2.5.1"


def accepts(rule, text):
    try:
        rule.parse_all(text)
    except ParseError:
        return False
    return True


def words(source, probes):
    class Grammar(Rule):
        pass

    Grammar.load_grammar(source, strict=False)
    return [accepts(Grammar("root"), text) for text in probes]


def observe(source, probes):
    # The packaged RFC 5234 grammar omits prose-val from element. For the
    # unprefixed prose cases both editions share the same production.
    shared_prose = "<" in source and ">" in source and "%" not in source
    original = ABNFGrammarRule if shared_prose else rfc5234.Rule
    old = accepts(original("rulelist"), source)
    new = accepts(ABNFGrammarRule("rulelist"), source)
    if not probes:
        return old, new
    results = words(source, probes) if old or new else None
    return old and results, new and results


for line in sys.stdin:
    print(json.dumps(observe(*json.loads(line))))
