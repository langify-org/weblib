"""Read exactly the supplied line endings. Isolate each generated grammar."""
import json
import sys

from abnf import ParseError, Rule, __version__
from abnf.parser import ABNFGrammarRule

assert __version__ == "2.5.1"


def accepts(rule, text):
    try:
        rule.parse_all(text)
    except ParseError:
        return False
    return True


def observe(source, probes):
    if not probes:
        return accepts(ABNFGrammarRule("rulelist"), source)

    class Grammar(Rule):
        pass

    Grammar.load_grammar(source, strict=False)
    return [accepts(Grammar("root"), text) for text in probes]


for line in sys.stdin:
    print(json.dumps(observe(*json.loads(line))))
