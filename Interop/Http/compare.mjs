import { execFileSync } from "node:child_process";
import { closeSync, mkdtempSync, openSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { text } from "node:stream/consumers";
import { isDeepStrictEqual } from "node:util";
import { lexical, media, response } from "./node.mjs";
import { record, terminalBackslash } from "./observe.mjs";
import { regressions, verify } from "./regressions.mjs";

const seed = process.env.WEBLIB_SEED ?? "20261221";
const dir = mkdtempSync(join(tmpdir(), "weblib-http-"));
const file = join(dir, "input.jsonl");
const rowsOf = s => s.trimEnd().split("\n").map(line => JSON.parse(line));

// Materialize inputs before invoking a peer, including during shrinking.
// Each invocation gets its own file descriptor and no peer reads another's output.
function invoke(path, count, cmd, args = []) {
  const fd = openSync(path, "r");
  try {
    const output = execFileSync(cmd, args, {
      stdio: [fd, "pipe", "pipe"], timeout: 60000, maxBuffer: 32 << 20, encoding: "utf8",
    });
    const results = rowsOf(output);
    if (results.length !== count) throw Error("incomplete peer response from " + cmd);
    return results;
  } finally {
    closeSync(fd);
  }
}

// Send only the two original spellings. Guava does all parsing,
// normalization and comparison, including duplicate multiplicities.
function guavaPairs(rows) {
  const kinds = ["typePair", "countPair", "boundaryPair", "beforeEquals", "afterEquals"];
  const pairs = rows.filter(r => kinds.includes(r.kind));
  if (!pairs.length) return new Map();
  const path = join(dir, "pairs");
  const encode = s => Buffer.from(s, "latin1").toString("base64");
  writeFileSync(path, pairs.map(r => encode(r.raw) + ":" + encode(r.other) + "\n").join(""));
  const results = invoke(path, pairs.length, process.env.WEBLIB_HTTP_GUAVA);
  return new Map(pairs.map((r, i) => [r, results[i]]));
}

function run(rows) {
  writeFileSync(file, rows.map(row => JSON.stringify({other: "", parts: [], ...row})).join("\n") + "\n");
  const guava = guavaPairs(rows);
  const lean = invoke(file, rows.length, ".lake/build/bin/httpSuite");
  const go = invoke(file, rows.length, process.env.WEBLIB_HTTP_GO);
  const py = invoke(file, rows.length, "python3", ["Interop/Http/peer.py"]);
  return rows.map((row, i) => ({row, ours: lean[i], go: go[i], py: py[i], guava: guava.get(row)}));
}

class Mismatch extends Error {
  constructor(test, a, b) {
    super(test + ": " + JSON.stringify(a) + " vs " + JSON.stringify(b));
    this.test = test;
  }
}

function check(test, a, b) {
  if (!isDeepStrictEqual(a, b)) throw new Mismatch(test, a, b);
}

async function compare({row, ours, go, py, guava}) {
  const {kind, raw} = row;
  switch (kind) {
    case "typePair": case "countPair": case "boundaryPair":
      check("Guava media equality", ours, guava);
      check("Well-formed comparison pair", typeof guava, "boolean");
      return;
    case "tokenPair": {
      const peer = [media(raw).spelling, media(row.other).spelling];
      check("Node serialization for token and quoted data", ours, peer);
      check("Same value after serialization", peer[0], peer[1]);
      return;
    }
    case "quoteStyle": case "preferred":
      check("Node compact serialization", ours, media(raw).spelling);
      return;
    case "boundary": case "compose":
      check("Go multipart " + kind, ours, go);
      return;
    case "fields": {
      const node = await response(row.fields);
      const names = row.keys.map(k => k.toLowerCase());
      check("h11 ordered lines", ours.ordered, py.ordered);
      check("h11 Connection options", ours.options, py.options);
      check("llhttp ordered lines", ours.ordered.flat(), node.raw);
      check("Node distinct", ours.distinct, names.map(k => node.distinct[k] ?? []));
      check("Go distinct", ours.distinct, go.distinct);
      const types = node.distinct["content-type"] ?? [];
      check("Repeated Content-Type lines", ours.repeated, types.length > 1 ? types : null);
      check("Go reverse proxy", ours.relayed, go.relayed);
      names.forEach((k, i) => {
        if (k === "set-cookie") check("Node cookies", ours.distinct[i], node.combined[k] ?? []);
        if (k.startsWith("x-")) check("Node comma-SP", ours.joined[i], node.combined[k] ?? null);
      });
      return;
    }
    case "lex": case "comment": case "quoted": case "quote": {
      for (const [rule, expected] of Object.entries(py))
        check("abnf " + rule, ours[rule === "field-name" ? "token" : rule], expected);
      const node = lexical(raw);
      check("Node field name", ours.token, node.token);
      check("Node field alphabet", ours.afterTrim, node.afterTrim);
      if (kind === "quoted") {
        const {params} = media("a/b;k=" + raw);
        check("Node unquote", ours.decoded, params[0]?.[1]);
      }
      return;
    }
    case "list":
      check("abnf sender Connection", ours, py);
      return;
    case "quotedList":
      // urllib removes quoting backslashes but retains the outer quotes.
      check("CPython quoted list", ours?.map(s => '"' + s + '"'), py);
      return;
    case "parameters":
      check("abnf parameters", ours, py);
      return;
    case "date": case "timeError": case "dateSyntax": case "pivot": {
      check("abnf HTTP-date", ours.syntax, py);
      if (kind === "dateSyntax") return;
      if (kind === "pivot") {
        // Distinct century policies. No Go agreement credit on these inputs.
        check("Go pivot century", ours.utc[0] - go.utc[0], 100);
        check("Go pivot remainder", ours.utc.slice(1), go.utc.slice(1));
        return;
      }
      check("Go UTC", ours.utc, go?.utc ?? null);
      check("Go IMF output", ours.output, go?.output ?? null);
      return;
    }
    case "partFields":
      check("CPython MIME fields and defaults", ours, py);
      return;
    case "lfOnly":
      check("strict CRLF envelope", ours, null);
      check("Go and CPython LF recovery", go?.payloads, py?.payloads);
      check("one LF-delimited part recovered", go?.payloads.length, 1);
      return;
    case "multipart": case "padded": {
      for (const [label, peer] of [["CPython", py], ["Go", go]]) {
        check(label + " boundary", ours.boundary, peer?.boundary);
        check(label + " payload", ours.payloads, peer?.payloads);
      }
      return;
    }
    case "beforeEquals": case "afterEquals": {
      check("abnf rejects whitespace at equals", ours, py.entries);
      check("strict parameter syntax", ours, null);
      check("Guava accepts space adjacent to equals", guava, true);
      const node = media(raw);
      check("Go MIME recovers the assignment", Object.keys(go.params).length, 1);
      check("Node MIME recovers the essence", node.essence, go.essence);
      if (kind === "beforeEquals") check("Node drops name with space", node.params, []);
      else {
        const [[key, value]] = node.params;
        check("Node keeps leading space", value[0], " ");
        check("Go omits leading space", [[key, value.slice(1)]], Object.entries(go.params));
      }
      return;
    }
    case "media": case "mediaSyntax": case "duplicate": case "escaped":
    case "extension": case "slots": {
      check("abnf Content-Type", ours?.entries ?? null, py.entries);
      if (kind === "mediaSyntax") return;
      const node = media(raw);
      check("Node essence", ours.essence, node.essence);
      // Compare ordered values only on surfaces for which the peer can
      // expose them. All spelling and multiplicity checks above still run.
      if (kind !== "duplicate") check("Node parameters", ours.params, node.params);
      if (kind === "media") {
        check("Go essence", ours.essence, go?.essence);
        check("Go parameter map", Object.fromEntries(ours.params), go?.params);
        check("CPython declared charset", Object.fromEntries(ours.params).charset ?? null,
          py.declaredCharset);
        if (terminalBackslash(raw)) {
          // Keep testing the affected class against the independent
          // modern header registry, with no legacy agreement credit.
          check("CPython modern charset", ours.charset, py.declaredCharset?.toLowerCase() ?? null);
        } else check("CPython charset", ours.charset, py.charset);
      } else {
        verify(kind, ours, node, go, check);
      }
      return;
    }
    default: throw Error("unexpected generator kind " + kind);
  }
}

// Retain the same failing comparison, even when deleting a byte would
// make the input malformed for some earlier adapter. Peer crashes are
// reported separately and never accepted as a smaller counterexample.
async function reduce(row, test) {
  let current = structuredClone(row);
  async function firstMatch(candidates) {
    if (candidates.length === 0) return null;
    let results;
    try {
      results = run(candidates);
    } catch {
      if (candidates.length === 1) return null;
      const half = candidates.length >> 1;
      return await firstMatch(candidates.slice(0, half)) ?? await firstMatch(candidates.slice(half));
    }
    for (const result of results) {
      try {
        await compare(result);
      } catch (e) {
        if (e instanceof Mismatch && e.test === test) return result.row;
      }
    }
    return null;
  }
  if (!await firstMatch([row])) return null;
  async function shrink(path) {
    // Try deletions in batches, including every single-byte deletion.
    // Reuse the peers' initialization across all variants in a batch.
    const parent = obj => path.slice(0, -1).reduce((o, k) => o[k], obj);
    const key = path.at(-1);
    let width = parent(current)[key].length;
    while (width > 0) {
      const value = parent(current)[key];
      const candidates = [];
      for (let i = 0; i + width <= value.length; i += Math.max(1, width >> 1)) {
        const next = structuredClone(current);
        parent(next)[key] = value.slice(0, i).concat(value.slice(i + width));
        candidates.push(next);
      }
      const smaller = await firstMatch(candidates);
      if (smaller) current = smaller;
      else width = width >> 1;
    }
  }
  for (const key of ["fields", "keys", "raw", "other", "body", "parts"])
    if (key in current) await shrink([key]);
  for (let i = 0; i < (current.parts?.length ?? 0); i++) await shrink(["parts", i]);
  for (let i = 0; i < current.fields.length; i++) {
    await shrink(["fields", i, 0]);
    await shrink(["fields", i, 1]);
  }
  return current;
}

try {
  // Decode UTF-8 across arbitrary pipe reads before splitting the JSONL.
  // Buffer the *entire* generated batch before starting comparisons.
  const generated = rowsOf(await text(process.stdin));
  await regressions(run);
  const results = run(generated);
  for (const [i, result] of results.entries()) {
    try {
      await compare(result);
    } catch (error) {
      const smaller = error instanceof Mismatch && await reduce(result.row, error.test);
      console.error("row", i, "input", JSON.stringify(result.row));
      if (!smaller) console.error("Replay the full batch to retain context.");
      else {
        console.error("Save this row as case.jsonl and replay with",
          "WEBLIB_HTTP_REPLAY=$PWD/case.jsonl nix develop .#http -c lake test -- Http");
        console.error(JSON.stringify(smaller));
        try { await compare(run([smaller])[0]); }
        catch (reduced) { console.error("Reduced discrepancy:", reduced.message); }
      }
      throw error;
    }
  }
  if (!process.env.WEBLIB_HTTP_REPLAY) {
    record(generated);
    console.log("| HTTP fields and Content-Type | " + generated.length +
      " checked | generated · seed " + seed + " · scopes and distinct profiles in Interop/README.md |");
  }
} catch (err) {
  console.error("Replay: WEBLIB_SEED=" + seed + " nix develop .#http -c lake test -- Http");
  throw err;
} finally {
  rmSync(dir, {recursive: true, force: true});
}
