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
observations("Uri", cases, {
  uri: ref(r => r.uri), absolute: ref(r => r.absolute), relative: ref(r => !r.uri),
  invalid: when("ref", r => !r.reference), rootless: when("edge", r => r.strict[2].startsWith("/")),
  authority: ref(r => r.parts[1] !== null), empty: ref(r => r.parts.includes("")),
  query: ref(r => r.parts[3] !== null), fragment: when("bytes", r => r.isFragment),
  invalidFragment: when("bytes", r => !r.isFragment), roundtrip: ref((r,s) => r.build === s),
  local: ref(r => r.local), merge: ref(r => !r.uri && r.parts[1] === null && /^[^/]/.test(r.parts[2])),
  guarded: ref(r => r.strict[1] === null && r.strict[2].startsWith("//")),
  dots: ref(r => /(^|\/)\.\.?($|\/)/.test(r.parts[2])),
  compatible: ref(r => JSON.stringify(r.strict) !== JSON.stringify(r.compat)),
  schemeCase: when("edge", (r,s) => s.startsWith("X:") && r.compat[0] === "x"),
  ipv4: host(r => r.kind === "ipv4"), ipv6: host(r => r.kind === "ipv6"),
  future: host(r => r.destination === "unsupported"), name: host(r => r.kind === "name"),
  idna: host(r => r.destination?.includes("xn--")), user: host(r => r.fields[0] !== null),
  emptyPort: host(r => r.fields[2] === ""), redacted: host(r => !r.clear && r.encrypted),
  secret: host(r => r.clear && !r.publish), restricted: host(r => r.fields[2] === "25" && !r.contact),
  rare: host(r => ["127.1","0x7f000001","0177.0.0.1"].includes(r.fields[1]) && !r.contact),
  escapes: when("bytes", r => /%[0-9A-F]{2}/.test(r.data)),
  reserved: when("bytes", r => r.data.includes("%2F") && r.fragment.includes("/")),
  charset: when("bytes", r => r.latin1.endsWith("%E9") && r.data.includes("%C3%A9")),
  malformed: when("bytes", r => r.bytes === null),
  nonUtf8: when("bytes", r => r.bytes && r.decoded === null),
  once: when("data", (r,s) => s.includes("%252F") && r.fields?.some(bs => bs.join() === "37,50,70")),
  nul: when("data", (r,s) => s.includes("%00") && !r.fields),
  backend: when("data", (r,s) => /%2F|%2E%2E|%0D/.test(s) && !r.fields),
  transport: when("data", r => r.transport[2].includes("%0D") && r.transport[4] === null),
  known: when("data", r => r.checkScheme !== null), denied: when("data", r => r.checkScheme === null),
  embedded: base("embedded"), enclosing: base("enclosing"), redirected: base("retrieval"),
  fallback: base("default"), relativeBase: base("relative"),
  suffix: when("context", r => r[0] !== null),
  durable: when("context", (r,s,t) => t === "durable" && /^[a-z]\d+\./.test(s) && !r[0]),
  meaning: when("context", r => r[1] !== null),
  conflict: when("context", (r,s,t,f,m) => m === "conflict" && !f.includes("#") && !r[1]),
  case: when("norm", (r,s) => /H\d+/.test(s) && /h\d+/.test(r[1])),
  percent: when("norm", (r,s) => s.includes("%2f%41") && r[2].includes("%2FA")),
  unreserved: when("norm", (r,s) => s.includes("%41") && !r.join("").includes("%41")),
  normalizedDots: when("norm", (r,s) => s.includes("/%2e/./") && !r[2].includes("./")),
  elided: when("profile", (r,s) => /:0*80(?=[/?#]|$)/.test(s) && !r[1].endsWith("80")),
  sameText: when("compare", r => r.text && r.exact),
  differentBases: when("compare", r => r.text && !r.exact),
  syntaxKey: when("compare", r => !r.exact && r.syntax),
  schemeKey: when("compare", r => !r.syntax && r.scheme),
  protocol: when("compare", r => !r.scheme && r.protocol),
  retrieval: when("compare", r => !r.scheme && r.retrieve),
}, "uriparser 1.0.3, Python abnf 2.5.1, Python stdlib and profile model");
