import { observations } from "../observations.mjs";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import { MIMEType } from "node:util";

const { createParser } = await import(pathToFileURL(process.env.WEBLIB_SSE_PEER + "/dist/index.js"));
const input = readFileSync(0, "utf8");
const lines = text => text.trimEnd().split("\n").map(line => JSON.parse(line));
const options = { input, encoding: "utf8", timeout: 60000, maxBuffer: 16 << 20 };
const rows = lines(input);
const actual = lines(execFileSync(".lake/build/bin/sseSuite", [], options));
const valid = lines(execFileSync("python3", ["Interop/Sse/wire.py"], {
  ...options, env: { ...process.env, PYTHONPATH: process.env.WEBLIB_ABNF_PEER, ABNF_NO_RUST: "1" },
}));
assert.equal(rows.length, valid.length);
assert.equal(rows.length, actual.length);

function expected({ origin, mime, closed, chunks }, wire) {
  const decoded = new TextDecoder().decode(Uint8Array.from(chunks.flat()));
  // TextDecoder normally strips the BOM. Leave that job to the parser on
  // the streaming path, including for a BOM split over three byte chunks.
  const decoder = new TextDecoder("utf-8", {ignoreBOM: true});
  // The callback exposes a JS number. Check both that number and the
  // original decimal value, using BigInt for lossless retry observations.
  const delays = decoded.split(/\r\n|\r|\n/).slice(0, -1).flatMap(line => {
    const m = /^retry: ?([0-9]+)$/.exec(line);
    return m ? [BigInt(m[1])] : [];
  });
  let position = 0;
  let lastEventId = "";
  let retry = null;
  let out = [];
  const parser = createParser({
    onId(id) { lastEventId = id; },
    onEvent({event, data}) {
      out.push({type: event || "message", data, origin, lastEventId, delivered: !closed});
    },
    onRetry(ms) {
      const exact = delays[position++];
      assert.equal(ms, Number(exact));
      retry = String(exact);
      out.push({retry});
    },
  });
  const frames = chunks.map(chunk => {
    out = [];
    parser.feed(decoder.decode(Uint8Array.from(chunk), {stream: true}));
    return [out, lastEventId];
  });
  out = [];
  parser.feed(decoder.decode());
  assert.deepEqual(out, []);
  assert.equal(position, delays.length);
  return {type: new MIMEType(mime).essence === "text/event-stream", decoded, frames,
    lastEventId, retry, wire};
}

rows.forEach((row,i) => assert.deepEqual(actual[i], expected(row,valid[i]), JSON.stringify(row)));

const cases = rows.map((row,i) => {
  const result = actual[i];
  const bytes = row.chunks.flat();
  const signals = result.frames.flatMap(([out]) => out);
  return {...row, ...result, bytes, text: result.decoded,
    events: signals.filter(x => x.type), delays: signals.filter(x => x.retry !== undefined),
    split: row.chunks.slice(1).map((_,j) => row.chunks[j].at(-1) + "," + row.chunks[j+1][0])};
});
const startsBom = bytes => bytes[0] === 239 && bytes[1] === 187 && bytes[2] === 191;
const callbacks = "eventsource-parser 4.1.3 and Node TextDecoder";
// Only unfinished scalar prefixes from the generator count as EOF truncation.
const incompleteTail = bytes => [[226,130], [240,159,146], [239,187]].some(prefix =>
  prefix.every((byte,i) => bytes.at(i-prefix.length) === byte));

observations("Sse", cases, {
  peers: ["node-builtins"],
  implementation: "Node MIMEType",
  predicates: {
    mime: r => r.type && r.mime !== "text/event-stream", otherMime: r => !r.type,
  },
}, {
  peers: ["python-stdlib", "python-abnf"],
  implementation: "Python UTF-8 codec and abnf 2.5.1",
  model: "Independent Python grammar for HTML §9.2.5",
  predicates: {
    wire: r => r.wire, invalid: r => !r.wire, empty: r => r.wire && !r.bytes.length,
    unicode: r => r.wire && /京|💡|尾/.test(r.text), nul: r => r.wire && r.text.includes("\0"),
  },
}, {
  peers: ["node-builtins"],
  implementation: "Node TextDecoder",
  predicates: {
    splitBom: r => startsBom(r.bytes) && r.chunks[0].length === 1,
    bom: r => startsBom(r.bytes) && !r.text.startsWith("\uFEFF"),
    doubleBom: r => startsBom(r.bytes.slice(3)) && r.text.startsWith("\uFEFF"),
    replacement: r => !r.wire && r.text.includes("��"),
    truncated: r => incompleteTail(r.bytes) && !r.wire && r.text.endsWith("�"),
  },
}, {
  peers: ["eventsource-parser", "node-builtins"],
  implementation: callbacks,
  predicates: {
    crlf: r => r.text.includes("\r\n"), cr: r => /\r(?!\n)/.test(r.text),
    lf: r => /(?<!\r)\n/.test(r.text), across: r => r.split.includes("13,10"),
    splitScalar: r => r.split.includes("240,159") && r.text.includes("💡"),
    reprocessByte: r => r.bytes.some((b,i,bs) => b === 226 && bs[i+1] === 130 && bs[i+2] < 128)
      && r.events.some(e => e.data.startsWith("�") && e.data.length > 1),
    early: r => r.frames.slice(0,-1).some(([out]) => out.some(e => e.type)),
    emptyChunk: r => r.events.length > 0 && r.chunks.some(bs => !bs.length),
    comment: r => /(^|[\r\n]):/.test(r.text) && r.events.length > 0,
    literal: r => r.text.includes("DATA:no") && r.events.some(e => e.data === ""),
    unknown: r => r.text.includes("unknown:") && r.events.length > 0,
    noColon: r => /(^|[\r\n])data[\r\n]/.test(r.text) && r.events.some(e => e.data === ""),
    space: r => r.events.some(e => e.data.startsWith(" ") && e.data.includes(":tail")),
    tab: r => r.events.some(e => e.data.includes("\n\t")),
    multiline: r => r.events.some(e => e.data.includes("\n") && e.data.endsWith("\n")),
    emptyData: r => r.events.some(e => e.data === ""),
    noData: r => r.text.startsWith("event: ghost") && r.events.length === 1 && r.events[0].type === "message",
    named: r => r.events.some(e => e.type !== "message"),
    reset: r => r.events[0]?.type !== "message" && r.events[1]?.type === "message",
    defaultType: r => r.text.startsWith("event:test") && r.events[0]?.type === "message",
    inheritedId: r => r.text.startsWith("id:") && r.events.length === 3 && !!r.events[0].lastEventId,
    clearedId: r => r.events.length === 3 && !!r.events[0].lastEventId && !r.events[2].lastEventId,
    nulId: r => r.text.includes("id: a\0b") && !!r.events[0]?.lastEventId,
    uncommittedId: r => r.text.includes("id: pending") && !!r.lastEventId && r.lastEventId !== "pending",
    discard: r => r.text.endsWith("data") && r.text.includes("id: pending") && r.events.length === 1,
  },
}, {
  peers: ["eventsource-parser", "node-builtins"],
  implementation: callbacks,
  model: "ASCII digit check and exact decimal value using BigInt",
  predicates: {
    retry: r => r.text.includes("retry: 00") && r.delays.length === 1,
    largeRetry: r => r.delays.some(d => BigInt(d.retry) > BigInt(Number.MAX_SAFE_INTEGER)),
    zeroRetry: r => r.retry === "0",
    beforeBlank: r => r.text.endsWith("data") && r.retry !== null,
    underscore: r => r.text.includes("retry:1_000") && r.delays.length === 1,
  },
}, {
  model: "JavaScript task delivery with caller-supplied origin and closed state",
  predicates: {
    open: r => r.events.some(e => e.delivered && e.origin === r.origin),
    closed: r => r.events.some(e => !e.delivered),
  },
});
