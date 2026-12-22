import { observations } from "../observations.mjs";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";

const input = readFileSync(0, "utf8");
const lines = text => text.trimEnd().split("\n").map(line => JSON.parse(line));
const options = { input, encoding: "utf8", timeout: 60000, maxBuffer: 16 << 20 };
const actual = lines(execFileSync(".lake/build/bin/uriSuite", [], options));
const peer = lines(execFileSync("python3", ["Interop/Uri/peer.py"], {
  ...options, env: { ...process.env, PYTHONPATH: process.env.WEBLIB_ABNF_PEER, ABNF_NO_RUST: "1" },
}));
const rows = lines(input);
assert.equal(rows.length, peer.length);
assert.equal(rows.length, actual.length);
rows.forEach((row, i) => assert.deepEqual(actual[i], peer[i], JSON.stringify(row)));
const cases = rows.map(([op, s, ...args], i) => ({op, s, args, out: actual[i]}));
const when = (name, test) => ({ op, s, args, out }) => op === name && test(out, s, ...args);
const ref = test => when("ref", (r, s, b) => r.reference && test(r, s, b));
const host = test => when("host", r => r && test(r));
const base = name => when("base", (r, s) => s === name && r !== null);
const parser = "uriparser 1.0.3";
const grammar = "Python abnf 2.5.1";
observations("Uri", cases, {
  implementation: grammar,
  predicates: {
    uri: ref(r => r.uri), absolute: ref(r => r.absolute), relative: ref(r => !r.uri),
    fragment: when("bytes", r => r.isFragment), invalidFragment: when("bytes", r => !r.isFragment),
  },
}, {
  implementation: parser + " and " + grammar,
  predicates: {
    invalid: when("ref", r => !r.reference),
    authority: ref(r => r.parts[1] !== null), empty: ref(r => r.parts.includes("")),
    query: ref(r => r.parts[3] !== null),
    merge: ref(r => !r.uri && r.parts[1] === null && /^[^/]/.test(r.parts[2])),
    dots: ref(r => /(^|\/)\.\.?($|\/)/.test(r.parts[2])),
    compatible: ref(r => JSON.stringify(r.strict) !== JSON.stringify(r.compat)),
  },
}, {
  implementation: parser,
  model: "Python component comparison and guarded serialization",
  predicates: {
    roundtrip: ref((r,s) => r.build === s),
    local: ref(r => r.local),
    guarded: ref(r => r.strict[1] === null && r.strict[2].startsWith("//")),
  },
}, {
  model: "Python edge cases for §5.2.2 resolution",
  predicates: {
    rootless: when("edge", r => r.strict[2].startsWith("/")),
    schemeCase: when("edge", (r,s) => s.startsWith("X:") && r.compat[0] === "x"),
  },
}, {
  implementation: "Python ipaddress, IDNA codec and platform numeric address parser",
  model: "Python host classification, name and address policy",
  predicates: {
    ipv4: host(r => r.kind === "ipv4"), ipv6: host(r => r.kind === "ipv6"),
    name: host(r => r.kind === "name"), idna: host(r => r.destination?.includes("xn--")),
    rare: host(r => ["127.1","0x7f000001","0177.0.0.1"].includes(r.fields[1]) && !r.contact),
  },
}, {
  model: "Python authority fields, unsupported host type and application policy",
  predicates: {
    future: host(r => r.destination === "unsupported"), user: host(r => r.fields[0] !== null),
    emptyPort: host(r => r.fields[2] === ""), redacted: host(r => !r.clear && r.encrypted),
    secret: host(r => r.clear && !r.publish), restricted: host(r => r.fields[2] === "25" && !r.contact),
  },
}, {
  implementation: "Python urllib.parse and character codecs",
  predicates: {
    escapes: when("bytes", r => /%[0-9A-F]{2}/.test(r.data)),
    reserved: when("bytes", r => r.data.includes("%2F") && r.fragment.includes("/")),
    charset: when("bytes", r => r.latin1.endsWith("%E9") && r.data.includes("%C3%A9")),
    nonUtf8: when("bytes", r => r.bytes && r.decoded === null),
  },
}, {
  implementation: "Python urllib.parse.unquote_to_bytes",
  model: "Python backend field boundaries and allowed bytes",
  predicates: {
    once: when("data", (r,s) => s.includes("%252F") && r.fields?.some(bs => bs.join() === "37,50,70")),
    nul: when("data", (r,s) => s.includes("%00") && !r.fields),
    backend: when("data", (r,s) => /%2F|%2E%2E|%0D/.test(s) && !r.fields),
  },
}, {
  model: "Python escape syntax, transport and scheme registry",
  predicates: {
    malformed: when("bytes", r => r.bytes === null),
    transport: when("data", r => r.transport[2].includes("%0D") && r.transport[4] === null),
    known: when("data", r => r.checkScheme !== null), denied: when("data", r => r.checkScheme === null),
  },
}, {
  implementation: "Python urllib.parse",
  model: "Python base selection from the supplied context",
  predicates: {
    embedded: base("embedded"), enclosing: base("enclosing"), redirected: base("retrieval"),
    relativeBase: base("relative"),
  },
}, {
  model: "Python fallback, persistence and media type policy",
  predicates: {
    fallback: base("default"),
    durable: when("context", (r,s,t) => t === "durable" && /^[a-z]\d+\./.test(s) && !r[0]),
    conflict: when("context", (r,s,t,f,m) => m === "conflict" && !f.includes("#") && !r[1]),
  },
}, {
  implementation: grammar,
  model: "Python suffix completion and media type interpretation",
  predicates: {
    suffix: when("context", r => r[0] !== null),
    meaning: when("context", r => r[1] !== null),
  },
}, {
  implementation: parser,
  predicates: {
    case: when("norm", (r,s) => /H\d+/.test(s) && /h\d+/.test(r[1])),
    percent: when("norm", (r,s) => s.includes("%2f%41") && r[2].includes("%2FA")),
    unreserved: when("norm", (r,s) => s.includes("%41") && !r.join("").includes("%41")),
    normalizedDots: when("norm", (r,s) => s.includes("/%2e/./") && !r[2].includes("./")),
  },
}, {
  implementation: parser,
  model: "Python scheme profile, base contexts and alias evidence",
  predicates: {
    elided: when("profile", (r,s) => /:0*80(?=[/?#]|$)/.test(s) && !/:0*80$/.test(r[1])),
    emptyElided: when("profile", (r,s) => /^X:\/\/[^/?#]*:(?=[/?#]|$)/.test(s) && !r[1].endsWith(":")),
    differentBases: when("compare", r => r.text && !r.exact),
    syntaxKey: when("compare", r => !r.exact && r.syntax),
    schemeKey: when("compare", r => !r.syntax && r.scheme),
    protocol: when("compare", r => !r.scheme && r.protocol),
    retrieval: when("compare", r => !r.scheme && r.retrieve),
  },
}, {
  model: "Python exact text and component equality",
  predicates: {
    sameText: when("compare", r => r.text && r.exact),
  },
});
