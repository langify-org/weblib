// Known differences remain visible. These diagnostics earn no peer
// agreement credit. Examples below never enter the generated sample count.
import assert from "node:assert/strict";
import { media, response } from "./node.mjs";

export function verify(kind, ours, node, go, check) {
  switch (kind) {
    case "duplicate": {
      check("duplicate occurrences retained", ours.unique, false);
      // Compare projections of the same independently generated pair.
      // Neither parser chooses the cases sent to the others.
      check("Node first occurrence", ours.params.slice(0, 1), node.params);
      const [first, second] = ours.params;
      check("Go accepts exactly equal duplicates", first[1] === second[1], go !== null);
      if (go !== null) check("Go coalesces", [first], Object.entries(go.params));
      break;
    }
    case "escaped":
      check("Go retains non-special escapes", Object.values(go.params).some(v => v.includes("\\")), true);
      break;
    case "slots":
      check("Go rejects empty intermediate slots", go, null);
      break;
    case "extension":
      check("Go handles RFC 2231 separately", Object.keys(go.params).some(k => k.includes("*")), false);
      break;
    default: throw Error("unknown diagnostic class");
  }
}

export async function regressions(run) {
  const fields = [["Content-Type","a/b"], ["content-type","a/c"]];
  const spliced = [["Content-Type",'a/b;x="'], ["content-type",'"']];
  const [conflict, split, joined, lf, before, after] = run([
    {kind:"fields", fields, keys:["content-type"], raw:"", body:""},
    {kind:"fields", fields:spliced, keys:["content-type"], raw:"", body:""},
    {kind:"media", fields:[], keys:[], raw:'a/b;x=", "', body:""},
    {kind:"lfOnly", raw:"multipart/mixed;boundary=a", body:"--a\n\n\n--a--", fields:[], keys:[]},
    {kind:"beforeEquals", raw:"a/b;x =y", other:"a/b;x=y", fields:[], keys:[], body:""},
    {kind:"afterEquals", raw:"a/b;x= y", other:"a/b;x=y", fields:[], keys:[], body:""},
  ]);
  assert.deepEqual(conflict.ours.repeated, ["a/b","a/c"]);
  assert.equal((await response(fields)).combined["content-type"], "a/b");
  assert.equal((await new Response("", {headers:fields}).blob()).type, "a/c");
  assert.deepEqual(split.ours.repeated, ['a/b;x="','"']);
  assert.equal((await response(spliced)).combined["content-type"], 'a/b;x="');
  assert.equal((await new Response("", {headers:spliced}).blob()).type, 'a/b;x=", "');
  assert.deepEqual(joined.ours.params, [["x",", "]]);
  assert.equal(lf.ours, null);
  assert.deepEqual(lf.py.payloads, [""]);
  assert.deepEqual(lf.go.payloads, [""]);
  for (const x of [before, after]) {
    assert.equal(x.ours, null);
    assert.equal(x.py.entries, null);
    assert.deepEqual(x.go.params, {x:"y"});
    assert.equal(x.guava, true);
  }
  assert.deepEqual(media(before.row.raw).params, []);
  assert.deepEqual(media(after.row.raw).params, [["x", " y"]]);

  const examples = [
    ["duplicate", "a/b;x=1;X=2", [["x", "1"], ["x", "2"]], null],
    ["duplicate", "a/b;x=1;x=1", [["x", "1"], ["x", "1"]], {x: "1"}],
    ["escaped", 'a/b;x="\\a"', [["x", "a"]], {x: "\\a"}],
    ["slots", "a/b;;", [], null],
    ["extension", "a/b;x*=a", [["x*", "a"]], {}],
    ["extension", "a/b;x*=utf-8''a", [["x*", "utf-8''a"]], {x: "a"}],
  ];
  const dates = [
    ["pivot", "Tuesday, 01-Jan-69 00:00:00 GMT", [2069,1,1,0,0,0], [1969,1,1,0,0,0]],
    ["date", "Sun Jan  1 00:00:00 2000", null, [2000,1,1,0,0,0]],
    ["date", "Sat, 31 Dec 2016 23:59:60 GMT", [2016,12,31,23,59,60], null],
  ];
  const charset = ["media", 'a/b;x="\\\\";charset=z'];
  const samples = examples.concat(dates, [charset]).map(([kind, raw]) =>
    ({kind, raw, body: "", fields: [], keys: []}));
  const results = run(samples);
  const escaped = results.at(-1);
  assert.equal(escaped.ours.charset, "z");
  assert.equal(escaped.py.charset, null);
  assert.equal(escaped.py.declaredCharset, "z");
  assert.equal(escaped.go.params.charset, "z");
  assert.equal(new Map(media(charset[1]).params).get("charset"), "z");
  examples.forEach(([kind, raw, expected, peer], i) => {
    const {ours, go, py} = results[i];
    assert.deepEqual(ours.params, expected, raw);
    assert.deepEqual(ours.entries, py.entries, raw);
    assert.deepEqual(media(raw).params, kind === "duplicate" ? [["x", "1"]] : expected, raw);
    assert.deepEqual(go?.params ?? null, peer, raw);
  });
  dates.forEach(([,raw,expected,peer], i) => {
    const {ours, go, py} = results[examples.length + i];
    assert.equal(py, true, raw);
    assert.equal(ours.syntax, py, raw);
    assert.deepEqual(ours.utc, expected, raw);
    assert.deepEqual(go?.utc ?? null, peer, raw);
  });
}
