"""Independent observations. uriparser supplies components, resolution
and syntax keys. Python abnf checks the wire grammar. Application choices
are explicit fixtures, not claims about a particular browser's policy."""
import ipaddress
import json
import os
import re
import socket
import subprocess
import sys
from urllib.parse import quote, unquote_to_bytes, urldefrag, urljoin

from abnf import ParseError, __version__
from abnf.grammars.rfc3986 import Rule

assert __version__ == "2.5.1"


def accepts(rule, text):
    try:
        Rule(rule).parse_all(text)
    except ParseError:
        return False
    return True


def split(raw):
    resource, hash_mark, fragment = raw.partition("#")
    rest, question, query = resource.partition("?")
    scheme, authority, path = re.fullmatch(
        r"(?:([a-zA-Z][a-zA-Z0-9+.\-]*):)?(?://([^/]*))?(.*)", rest
    ).groups()
    return [scheme, authority, path, query if question else None, fragment if hash_mark else None]


def authority(raw):
    return list(re.fullmatch(r"(?:([^@]*)@)?(\[.*\]|[^:]*)(?::([0-9]*))?", raw).groups())


def profile(key):
    scheme, auth, path, query, fragment = key
    if scheme == "x" and auth is not None:
        user, host, port = authority(auth)
        if not port or int(port) == 80:
            port = None
        if user is None and port is None:
            auth = "" if host == "local" else host
        else:
            auth = ("" if user is None else user + "@") + (host or "local")
            if port:
                auth += ":" + port
        path = path or "/"
    return [scheme, auth, path, query, fragment]


def refs(raw, base, peer):
    valid = accepts("URI-reference", raw)
    assert valid == (peer is not None), raw
    parts, strict, compat = peer or (None, None, None)
    if valid:
        assert parts == split(raw), (raw, parts)
        # uriparser protects serialization with "/." in front of a path
        # starting with "//" without authority. Verify that spelling and
        # compare the pre-serialization components required by §5.2.
        if parts[2].startswith("/.//") and parts[1] is None and split(base)[1] is None:
            assert strict == compat == [split(base)[0], None, *parts[2:]]
            strict = compat = [strict[0], None, parts[2][2:], *parts[3:]]
    return dict(uri=accepts("URI", raw), absolute=accepts("absolute-URI", raw),
                reference=valid, parts=parts, build=raw if valid else None,
                strict=strict, compat=compat, local=strict[:-1] == split(base)[:-1] if valid else None)


def edge(raw, base):
    # Rootless paths and case-insensitive scheme reuse. The first path
    # segment can be cancelled while its following slash stays in the input.
    parsed = split(raw)
    scheme, auth, path, query, fragment = parsed
    bs, ba, bp, _, _ = split(base)
    strict_path = re.sub(r"^[^/]+/\.\./", "/", path)
    strict = [scheme, auth, strict_path, query, fragment]
    compat = strict
    if scheme.lower() == bs.lower():
        directory = bp.rpartition("/")[0]
        compat = [bs, ba, directory + "/" + strict_path.lstrip("/"), query, fragment]
    return refs(raw, base, [parsed, strict, compat])


def octets(s, t, f):
    bs = None if re.search("%(?![0-9a-fA-F]{2})", t) else unquote_to_bytes(t)
    decoded = None
    if bs is not None:
        try:
            decoded = bs.decode()
        except UnicodeDecodeError:
            pass
    return dict(data=quote(s, safe=""), latin1=quote((t + "é").encode("latin1"), safe=""), fragment=quote(s), isFragment=accepts("fragment", f),
                bytes=list(bs) if bs is not None else None, decoded=decoded)


def host_kind(host):
    if host.startswith("["):
        if host[1].lower() == "v":
            return "future", "unsupported"
        ipaddress.IPv6Address(host[1:-1])
        return "ipv6", "6:" + host[1:-1].lower()
    try:
        ipaddress.IPv4Address(host)
        return "ipv4", "4:" + host
    except ipaddress.AddressValueError:
        pass
    try:
        ascii_name = unquote_to_bytes(host).decode().encode("idna").decode().lower()
        if re.fullmatch(r"(?:(?!-)[a-z0-9-]+(?<!-)\.)*(?!-)[a-z0-9-]+(?<!-)\.?", ascii_name):
            return "name", "dns:" + ascii_name
    except UnicodeError:
        pass
    return "name", None


def hosts(raw, public):
    if not accepts("authority", raw):
        return None
    user, host, port = fields = authority(raw)
    kind, destination = host_kind(host)
    pw = bool((user or "").partition(":")[2])
    n = int(port or 80)
    # Use the platform's numeric interpretation, never call getaddrinfo.
    if kind == "ipv6":
        blocked = ipaddress.IPv6Address(host[1:-1]).is_loopback
    else:
        try:
            blocked = ipaddress.ip_address(socket.inet_aton(host)).is_loopback
        except OSError:
            blocked = not host
    return dict(fields=fields, kind=kind, destination=destination, display=[host, port],
                contact=(n == 80 or 1024 <= n <= 65535) and not blocked, publish=not pw and public == "yes",
                clear=not pw, encrypted=True)


def compare(x, y, evidence, a, b):
    if not split(x)[0]:
        # Equal relative strings, two different retrieval directories.
        a, b = a[1], b[1]
    p, q = profile(a), profile(b)
    redirect = q.copy()
    redirect[2] += "/"
    return dict(text=x == y, exact=(split(x) == split(y) if split(x)[0] else a == b), syntax=a == b, scheme=p == q,
                protocol=p == q or (evidence == "both" and p == redirect), retrieve=p[:-1] == q[:-1])


def data(s, mode):
    scheme, auth, path, query, frag = split(s)
    transport = [scheme, auth, path, query, None]
    admitted = ["x", auth, path, query, None] if scheme.lower() == "x" and auth else None
    segments = [unquote_to_bytes(x) for x in path.split("/")]
    fields = []
    if auth is not None:
        user, host, _ = authority(auth)
        if user is not None:
            fields.extend(unquote_to_bytes(x) for x in user.split(":"))
        fields.append(unquote_to_bytes(host))
    fields += segments
    fields.extend(unquote_to_bytes(x) for x in re.split("[&=]", query))
    fields.append(unquote_to_bytes(frag))
    reject = any(x == b".." or re.search(rb"[/\r\n]", x) for x in segments)
    reject |= mode != "binary" and any(0 in x for x in fields)
    return dict(fields=None if reject else list(map(list, fields)), transport=transport, checkScheme=admitted)


def observe(row, c):
    op, s, *args = row
    if op == "ref":
        return refs(s, *args, next(c))
    if op == "edge":
        return edge(s, *args)
    if op == "norm":
        return next(c)
    if op == "profile":
        return profile(next(c))
    if op == "compare":
        return compare(s, *args, next(c), next(c))
    if op == "bytes":
        return octets(s, *args)
    if op == "host":
        return hosts(s, *args)
    if op == "data":
        return data(s, *args)
    if op == "base":
        source, relative = args
        if s == "none":
            return None
        if s == "default":
            return "https://fallback.test"
        return urldefrag(urljoin(source, relative) if s == "relative" else source).url
    if op == "context":
        time, fragment, media = args
        short = (time == "short" and accepts("relative-ref", s) and s and not s.startswith("/")
                 and accepts("URI", "x://" + s))
        known = media in ("agree", "partial") and accepts("fragment", fragment)
        return ["x://" + s if short else None, fragment if known else None]
    raise ValueError(row)


def queries(rows):
    for row in rows:
        if row[0] == "ref":
            yield row
        if row[0] == "compare" and not split(row[1])[0]:
            yield ["ref", row[1], "x://base/a/p"]
            yield ["ref", row[2], "x://base/b/p"]
            continue
        if row[0] in ("norm", "profile", "compare"):
            yield ["norm", row[1]]
        if row[0] == "compare":
            yield ["norm", row[2]]


rows = [json.loads(line) for line in sys.stdin]
wire = "\n".join(map(json.dumps, queries(rows)))
output = subprocess.run([os.environ["WEBLIB_URI_PEER"]], input=wire, capture_output=True,
                        text=True, check=True)
c = map(json.loads, output.stdout.splitlines())
for row in rows:
    print(json.dumps(observe(row, c)))
assert list(c) == []
