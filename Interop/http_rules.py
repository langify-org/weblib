"""Third-party RFC grammar, IP, status and redirect checks. No network I/O."""
import ipaddress
import json
import sys

from abnf.grammars.rfc9110 import Rule
from abnf.parser import ParseError, Rule as Grammar


def result(name, value):
    if name == "@status":
        from http import HTTPStatus

        try:
            s = HTTPStatus(value)
        except ValueError:
            return None
        return [s.is_informational, s.is_success, s.is_redirection,
                s.is_client_error, s.is_server_error]
    if name == "@redirect":
        from urllib.error import HTTPError
        from urllib.request import HTTPRedirectHandler, Request

        status, method = value
        request = Request("https://x/a", method=method, headers={
            "Content-Type": "text/plain", "Content-Length": "5", "X": "a"})
        try:
            result = HTTPRedirectHandler().redirect_request(
                request, None, status, "", {}, "https://x/b")
        except HTTPError:
            return None
        return [result.get_method(), sorted(k.lower() for k in result.headers)]
    if name == "@packed":
        try:
            return list(ipaddress.ip_address(value.strip("[]")).packed)
        except ValueError:
            return None
    try:
        (digits if name == "@code" else Rule(name)).parse_all(value)
        return True
    except ParseError:
        return False


rules = json.loads(sys.argv[1])
if any(name == "@code" for name, _ in rules):
    digits = Grammar.create("weblib-status = 3DIGIT")
for line in sys.stdin:
    case = json.loads(line)
    print(json.dumps([result(name, case[key]) for name, key in rules]))
