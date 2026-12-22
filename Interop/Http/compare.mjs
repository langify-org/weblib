import { observations } from "../observations.mjs";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { validateHeaderName, validateHeaderValue } from "node:http";
import { MIMEType } from "node:util";
import { expected, lower } from "./model.mjs";

const input = readFileSync(0,"utf8");
const lines = text => text.trimEnd().split("\n").map(line => JSON.parse(line));
const options = { input, encoding: "utf8", timeout: 90000, maxBuffer: 32 << 20 };
const cases = lines(input);
const actual = lines(execFileSync(".lake/build/bin/httpSuite", [], options));
const grammar = lines(execFileSync("python3", ["Interop/Http/grammar.py"], {
  ...options, env: { ...process.env, PYTHONPATH: process.env.WEBLIB_ABNF_PEER, ABNF_NO_RUST: "1" },
}));
assert.equal(actual.length,cases.length);
assert.equal(grammar.length,cases.length);

function succeeds(f) {
  try { f(); return true; }
  catch (e) {
    if (e instanceof TypeError) return false;
    throw e;
  }
}

function compare(r,i) {
  const a = actual[i];
  assert.deepEqual(a.syntax,grammar[i]);
  assert.deepEqual(a,expected(r));
  assert.equal(a.syntax[0],succeeds(() => validateHeaderName(r.name)));
  const permitted = succeeds(() => validateHeaderValue("x",r.raw));
  assert.equal(a.syntax[1],permitted && !/^[ \t]|[ \t]$/.test(r.raw));
  // Fetch Headers combines list fields and exposes Set-Cookie separately.
  // It does not diagnose a repeated singleton or preserve outer OWS.
  const vs = a.fields.values;
  const key = lower(r.key);
  let headers = false;
  if (vs.every(v => !/^[ \t]|[ \t]$/.test(v) && succeeds(() => validateHeaderValue("x",v)))
      && a.fields.joined[0] !== "duplicate") {
    const h = new Headers();
    for (const [k,v] of r.headers) if (lower(k) === key) h.append(k,v);
    if (key === "set-cookie") assert.deepEqual(h.getSetCookie(),vs);
    else assert.equal(h.get(key),a.fields.joined[1] ?? null);
    headers = true;
  }
  // MIMEType has a first-occurrence map. Compare exactly that projection,
  // testing the full sequence and invalid spellings independently above.
  let mime = false;
  if (a.media.length) {
    const m = new MIMEType(r.media);
    const [type,[subtype,ps]] = a.media[0];
    assert.equal(m.essence,lower(type+"/"+subtype));
    const first = new Map();
    for (const [k,[v]] of ps.filter(Boolean)) if (!first.has(lower(k))) first.set(lower(k),v);
    assert.deepEqual([...m.params],[...first]);
    mime = true;
  }
  return { ...r, a, key, vs, fetched:headers, mime };
}

const rows = cases.map((r,i) => {
  try { return compare(r,i); }
  catch (error) { console.error(JSON.stringify(r)); throw error; }
});
const repeated = r => r.vs.length > 1;
const controls = /[\0\r\n]/;
observations("Http", rows, {
  implementation: "Python abnf 2.5.1 (RFC 9110 grammar)",
  predicates: {
    field: r => r.a.syntax[1], badField: r => !r.a.syntax[1],
    ows: r => r.a.syntax[2] && !r.a.syntax[3], rws: r => r.a.syntax[3],
    bws: r => r.a.syntax[4] && !!r.ws, badSpace: r => !r.a.syntax[2],
    quote: r => r.a.syntax[5], badQuote: r => !r.a.syntax[5],
    nested: r => r.a.syntax[6] && r.comment.startsWith("(("),
    badComment: r => !r.a.syntax[6],
    params: r => r.a.syntax[7] && !!r.suffix, badEquals: r => !r.a.syntax[7] && / =|= /.test(r.suffix),
    emptySlot: r => r.a.parameters[0]?.includes(null),
    media: r => r.a.syntax[8], badMedia: r => !r.a.syntax[8],
  },
}, {
  implementation: "Python abnf 2.5.1 and Node HTTP validateHeaderName",
  predicates: {
    token: r => r.a.syntax[0], badToken: r => !r.a.syntax[0], emptyName: r => !r.name,
  },
}, {
  implementation: "Node HTTP validateHeaderValue",
  predicates: {
    obs: r => r.a.syntax[1] && /[\x80-\xff]/.test(r.raw),
    control: r => controls.test(r.raw),
  },
}, {
  implementation: "Node Fetch Headers",
  predicates: {
    single: r => r.fetched && r.vs.length === 1,
    join: r => r.fetched && repeated(r) && r.key !== "set-cookie",
    multipleMembers: r => r.fetched && repeated(r) && r.key === "accept" && r.vs[0].includes(","),
    mixed: r => r.fetched && repeated(r) && r.key !== r.headers[0][0] && r.headers.some(([k]) => k === r.key),
    cookies: r => r.fetched && r.key === "set-cookie" && repeated(r),
  },
}, {
  implementation: "Node MIMEType (essence and first values of valid media types)",
  predicates: {
    essence: r => r.mime && /[A-Z]/.test(r.a.media[0][0] + r.a.media[0][1][0]),
    unquoted: r => r.mime && r.a.media[0][1][1].some(p => p && !p[1][1]),
    quoted: r => r.mime && r.a.media[0][1][1].some(p => p?.[1][1]),
  },
}, {
  model: "Independent JavaScript recognizers, ordered groups, field policies and media interpretation",
  predicates: {
    distinct: r => !r.a.fields.sameName,
    versions: r => !!r.vs.length && r.a.fields.meaning[0] === r.a.fields.meaning[1],
    absent: r => !r.vs.length && r.a.fields.meaning[0] !== r.a.fields.meaning[1],
    extension: r => !r.a.fields.ignorable, ignored: r => r.vs.length && r.a.fields.ignorable,
    core: r => r.a.fields.core, missingCore: r => !r.a.fields.core,
    forward: r => r.vs.length && !r.bits.slice(0,3).includes(true),
    nominated: r => r.vs.length && r.bits[0],
    blocked: r => r.vs.length && !r.bits[0] && r.bits[1],
    transformed: r => r.vs.length && !r.bits[0] && !r.bits[1] && r.bits[2],
    dropped: r => !r.a.fields.forwards, unknownHeader: r => r.a.fields.header.length < r.headers.length,
    unknownTrailer: r => r.a.fields.trailer.length < r.trailers.length,
    reordered: r => r.a.fields.sameOrder && r.headers[0]?.[0] !== r.output[0]?.[0],
    reversed: r => repeated(r) && !r.a.fields.sameOrder && r.output.length === r.headers.length,
    priority: r => !r.a.fields.priority, first: r => r.headers.length > 1 && r.a.fields.priority,
    partial: r => !r.bits[7] && r.bits[8], complete: r => r.a.fields.apply,
    separate: r => r.a.fields.view?.[0] === "separate" && r.key !== "set-cookie",
    invalidJoin: r => r.a.fields.view === null,
    separator: r => r.a.fields.view?.[0] === "combined" && repeated(r) && r.ws !== " ",
    duplicate: r => r.a.fields.joined[0] === "duplicate",
    across: r => !r.a.fields.sender && r.vs.length && ["host","content-type"].includes(r.key) &&
      r.trailers.some(([k]) => lower(k) === r.key),
    producer: r => r.a.fields.sender && repeated(r),
    overflow: r => !r.a.limits.fits && r.a.limits.server, fits: r => r.a.limits.fits && r.a.limits.server,
    silent: r => !r.a.limits.fits && r.status === null,
    wrongStatus: r => !r.a.limits.fits && r.status >= 500,
    discard: r => r.a.limits.client?.length === 0,
    truncate: r => r.a.limits.client?.[0]?.length < r.raw.length,
    unsafe: r => r.raw.length > r.limit && r.bits[9] !== r.bits[10] && r.action > 0,
    trim: r => r.raw !== r.a.limits.trim, ascii: r => r.a.limits.ascii,
    opaque: r => r.a.syntax[1] && !r.a.limits.ascii && r.a.limits.clean === r.raw,
    replace: r => controls.test(r.raw) && r.a.limits.clean !== null,
    reject: r => controls.test(r.raw) && r.a.limits.clean === null,
    keepCtl: r => /\x1f/.test(r.a.limits.clean), rejectCtl: r => /\x1f/.test(r.raw) && r.a.limits.clean === null,
    min: r => r.csv === "" && r.low > 0, zero: r => r.a.lists[0][0]?.length === 0,
    max: r => r.bits[19] && r.high === 1 && /^[A-Z]\d+,x$/.test(r.csv) && !r.a.lists[1].length,
    list: r => r.a.lists[0][0]?.length > 1, comma: r => r.a.lists[0][0]?.some(x => x.includes(",")),
    tolerated: r => !r.a.lists[0].length && r.a.lists[1].length,
    exhausted: r => r.budget < 2 && r.low <= 1 && !r.bits[19] && /^,\t[A-Z]\d+,$/.test(r.csv),
    noBws: r => !r.a.space[2][0] && r.a.space[2][1][1] === "",
    overwrite: r => !r.bits[19] && r.bits[20] && !!r.ws && r.a.space[0][1][0],
    readable: r => r.bits[19] && r.ws === " ", longSpace: r => r.a.syntax[3] && r.ws.length > 1,
    escaped: r => r.a.escape[0] && r.quoted.includes("\\"),
    unnecessary: r => r.a.escape[0] === false, commentEscape: r => r.a.comment[0] === false,
    denied: r => r.a.comment.length && !r.a.allowed.length, permitted: r => r.a.allowed.length,
    duplicateParams: r => r.a.media.length && /; x=.+;X=/.test(r.media),
    sameParameter: r => r.a.meaning.equivalent[0] && r.media.includes(";k=") && r.media.includes('"') !== r.other.includes('"'),
    equivalent: r => r.a.meaning.equivalent[0] && r.media !== r.other,
    different: r => r.a.meaning.equivalent[0] === false, charset: r => r.a.meaning.charset && r.charset !== lower(r.charset),
    case: r => r.a.meaning.equivalent[0] && /CHARSET/.test(r.media) && r.media !== r.other,
    charsetKnown: r => r.a.meaning.charsets[0] && /charset=/i.test(r.media),
    charsetUnknown: r => r.a.meaning.charsets[0] === false,
    fieldUnknown: r => r.key.startsWith("x-") && r.a.meaning.registry[0] === false,
    mediaUnknown: r => r.a.meaning.registry[0] === false && r.media.startsWith("X/"),
    registered: r => r.a.meaning.registry[0], unregistered: r => r.a.meaning.registry[0] === false,
    inspectionFailed: r => r.a.meaning.resolved[0] === null,
    noBoundary: r => lower(r.media).startsWith("multipart/") && r.a.meaning.multipart[0] === false &&
      !/boundary/i.test(r.media) && r.breaks.every(b => b === "\r\n"),
    multipart: r => r.a.meaning.multipart[0], bareBreak: r => r.a.meaning.multipart[0] === false &&
      lower(r.media).startsWith("multipart/") && /boundary/i.test(r.media) && r.breaks.includes("\n"),
    enclosed: r => r.a.meaning.target === "enclosed", selected: r => r.a.meaning.target === "selected",
    coded: r => !r.a.meaning.target, omit: r => !r.a.meaning.sends,
    declared: r => Array.isArray(r.a.meaning.chosen[0]), missing: r => r.a.meaning.permitted.length === 2,
    examine: r => r.a.meaning.chosen[0] === "examine", fallback: r => r.a.meaning.chosen[0] === "default",
    repeatedType: r => r.key === "content-type" && repeated(r) && !r.a.meaning.permitted.length,
    invalidType: r => r.key === "content-type" && r.vs.length === 1 && !r.a.meaning.permitted.length,
  },
});
