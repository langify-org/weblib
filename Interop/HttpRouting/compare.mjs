import assert from "node:assert/strict";
import { compare } from "../http.mjs";

const lower = s => s.toLowerCase();
const token = /^[!#$%&'*+.^_\x60|~A-Za-z0-9-]+$/;
const conventional = ["proxy-connection","keep-alive","te","transfer-encoding","upgrade"];

function forward(r,c,peer) {
  const b = r.bits;
  assert.equal(c.syntax.length,Number(peer));
  if (peer) assert.deepEqual(c.syntax[0],r.raw ? r.raw.split(",").map(s=>s.trim()) : []);
  const headers = [["X","a"],["Cache-Control","private"],[r.ext,"0"],["Y","b"]];
  if (b[0]) headers.push(["Connection",r.raw]);
  if (b[1]) headers.push(["cONNECTION","x"]);
  headers.push(["X","c"],["TE","trailers"],["Upgrade","b"]);
  const trailers = [["x","t"],[r.ext,"2"],["Z","s"],["Keep-Alive","f"]];
  const lines = headers.filter(([k])=>lower(k)==="connection").map(([,v])=>v);
  const raw = lines.join(", ");
  const pieces = raw==="" ? [] : raw.split(",").map(s=>s.trim());
  const opts = pieces.filter(Boolean);
  const ok = opts.every(x=>token.test(x)) && pieces.length-opts.length<=3;
  const names = new Set(ok ? opts.map(lower) : []);
  assert.deepEqual(c.options,ok ? [lines.length ? opts : null] : []);
  assert.equal(c.producer,b[2] && opts.length===pieces.length && !names.has("cache-control") &&
    names.has("upgrade") && names.has("te"));
  assert.equal(c.ignore,!names.has("upgrade"));
  assert.equal(c.reserved,b[4]||b[5]);
  const blocked = new Set(["connection",...names,...(b[3] ? conventional : [])]);
  const retain = fs => fs.filter(([k])=>!blocked.has(lower(k)));
  assert.deepEqual(c.out,ok ? [{
    headers:retain(headers),trailers:retain(trailers),body:[0,1],version:2
  }] : []);
  return names;
}

function route(r,x) {
  const b = r.bits;
  const secured = b.slice(8,12).every(Boolean);
  assert.equal(x.route,b[6] ? "cache" : b[7] ? "/b" : "https");
  assert.deepEqual(x.path,r.hops.toReversed());
  assert.deepEqual(x.buffer,[r.hops.flatMap(n=>[n,0])]);
  assert.deepEqual(x.checks,[
    b[8] && b[17] && b[12],secured && b[12],!b[13] || b[18],!b[13] || b[19],
    !(b[20] && !b[21] && !b[22]),b[14] || (b[15] && !b[23]),b[24]!==b[12],
    !(b[25] && !b[26]),!b[28] || (b[16] && b[27]),!b[29] || !b[33] || b.slice(30,33).some(Boolean),
  ]);
}

// The Via generator only introduces comma separators before a space.
// A comma in its generated comments has no space after it.
function viaMember(raw) {
  const [,protocol,host,port,comment] = raw.match(/^(\S+)\s+([^:\s]+)(?::(\d*))?(?:\s+(.+))?$/);
  const components = protocol.split("/");
  return [components.length===2 ? components[0] : null,components.at(-1),host,port??null,comment??null];
}
function history(r,h,peer) {
  const b = r.bits;
  const v = r.via ? r.via.split(", ").map(s=>s.trim()) : [];
  assert.deepEqual(h.syntax,peer ? [v.map(viaMember)] : []);
  assert.equal(h.port,r.port===null ? (b[44] ? "80" : null) : r.port ? String(BigInt(r.port)) : null);
  const x = [null,"1.1","x",r.port,"(a)"];
  const y = [null,"1.1","y",r.port,null];
  const z = [null,b[34]?"1.1":"1.0","z",r.port,"(a)"];
  const alias = [null,"1.1","r",null,"(a)"];
  assert.deepEqual(h.records,[b[35] && b[36],false,b[35]]);
  const seq = [y,z];
  if (!b[37]) seq.push(b[38] ? alias : x);
  assert.deepEqual(h.push,(b[37] ? r.agent===2 : b[35] && (!b[38] || b[36])) ? seq : null);
  assert.equal(h.comment,b[45]);
  assert.deepEqual(h.protect,b[46] || !b[47] ? x : [null,"1.1","a",null,"(a)"]);
  const selected = [x], keep = [alias,alias];
  (b[40] ? selected : keep).push(y);
  (b[43] ? selected : keep).push(z);
  const ok = selected.length>1 && new Set(selected.map(v=>v[1])).size===1;
  assert.deepEqual(h.collapse,ok ? keep : null);
  assert.equal(h.advised,selected.length===1 || (b[39] && (!b[43] || (b[41] && b[42]))));
}

function negotiate(r,n,peer) {
  const b = r.bits;
  const parts = r.upgrade ? r.upgrade.split(",").map(s=>s.trim().split("/")) : [];
  assert.deepEqual(n.syntax,peer ? [parts.map(([name,version])=>[name,version??null])] : []);
  const offers = b[49] ? r.requested : [];
  const selected = b[48] ? r.selected.map(lower) : [];
  assert.deepEqual(n.offers,offers);
  assert.equal(n.match,b[55]);
  const desc = xs => xs.join("")===xs.toSorted().reverse().join("");
  const stack = selected.every(p=>offers.map(lower).includes(p)) && selected.length>0 &&
    selected.join("")===[...new Set(selected)].sort().join("");
  let advertise = !selected.includes("c");
  if (r.status===101) advertise &&= stack;
  else advertise &&= desc(selected) && (r.status!==426 || selected.length>0);
  assert.deepEqual(n.checks,[
    !b[48] || b[50],desc(r.requested.map(lower)),stack,advertise,
    b[51] && b[52] && (b[53] || b[56]) && (!b[54] || b[57]),
    b[58] && !b[59],b[60] && b[61],
  ]);
}

function check(r,a,[connection,via,upgrade]) {
  const names = forward(r,a.connection,connection);
  route(r,a.routing);
  history(r,a.history,via);
  negotiate(r,a.negotiation,upgrade);
  return {connection,viaOk:via,upgradeOk:upgrade,names,c:a.connection,x:a.routing,h:a.history,n:a.negotiation};
}

compare("HttpRouting",[["Connection","raw"],["Via","via"],["Upgrade","upgrade"]],check,{
  implementation:"abnf 2.5.1, RFC 9110 field grammars",
  predicates:{
    options:r=>r.connection && r.raw.length, badOption:r=>!r.connection,
    via:r=>r.viaOk && r.via, badVia:r=>!r.viaOk,
    protocols:r=>r.upgradeOk && r.upgrade, badUpgrade:r=>!r.upgradeOk,
  },
},{
  model:"JS ordered field filter, hop history, authority and upgrade negotiation",
  predicates:{
    present:r=>r.c.options[0]?.length, absent:r=>r.c.options[0]===null,
    empty:r=>r.c.options[0]?.length===0, invalid:r=>!r.c.options.length,
    producer:r=>r.c.producer, forbidden:r=>r.names.has("cache-control") && !r.c.producer,
    disabled:r=>!r.bits[2] && !r.c.producer, ignored:r=>r.c.ignore, reserved:r=>!r.c.reserved,
    strip:r=>r.names.has("x") && r.c.out.length, extra:r=>r.bits[3] && !r.names.has("te") && r.c.out.length,
    pass:r=>!r.names.has(lower(r.ext)) && r.c.out.length, alias:r=>r.names.has("upgrade"),
    cache:r=>r.x.route==="cache", proxy:r=>r.x.route==="/b", origin:r=>r.x.route==="https",
    chain:r=>r.hops[0]!==r.hops[2], dispatch:r=>r.x.checks[0], mismatch:r=>!r.bits[12],
    secure:r=>r.x.checks[1], insecure:r=>r.bits[12] && !r.x.checks[1],
    self:r=>!r.x.checks[2], protected:r=>r.bits[13] && r.x.checks[2], local:r=>!r.x.checks[3],
    unknown:r=>!r.x.checks[4], buffered:r=>r.x.buffer[0].length>2, fqdn:r=>!r.x.checks[5] && r.bits[23],
    domain:r=>r.x.checks[5] && !r.bits[14], rewrite:r=>r.x.checks[6] && r.bits[24], path:r=>!r.x.checks[6],
    transform:r=>r.x.checks[7] && !r.bits[26], noTransform:r=>!r.x.checks[7],
    signal:r=>r.x.checks[8] && r.bits[28], noSignal:r=>!r.x.checks[8], header:r=>!r.x.checks[9],
    nested:r=>r.viaOk && r.via.includes("(a(b)"), spelling:r=>r.viaOk && r.via.includes(":00"),
    fallback:r=>r.port===null && r.h.port, noDefault:r=>r.port===null && !r.h.port,
    proxyVia:r=>r.agent===0 && r.h.push, gateway:r=>r.agent===1 && !r.h.push,
    optional:r=>r.agent===2 && r.bits[37], pseudonym:r=>r.h.records[0],
    comment:r=>r.h.comment, hide:r=>r.h.protect[2]==="a", disclose:r=>r.bits[46] && r.bits[47],
    merged:r=>r.h.collapse, conflict:r=>r.bits[43] && !r.bits[34] && !r.h.collapse,
    caution:r=>r.h.collapse && !r.h.advised, intervening:r=>r.h.collapse && !r.bits[40],
    match:r=>r.n.match, version:r=>!r.n.match, missing:r=>!r.n.checks[0], preference:r=>!r.n.checks[1],
    old:r=>!r.bits[49] && r.requested.length, layers:r=>r.n.checks[2] && r.selected.length>1,
    unoffered:r=>r.status===101 && r.bits[48] && !r.n.checks[2] && r.selected.length,
    switch:r=>r.status===101 && r.n.checks[3], required:r=>r.status===426 && !r.n.checks[3],
    advertise:r=>r.status===200 && r.bits[48] && r.n.checks[3],
    honor:r=>r.n.checks[4] && !r.bits[53], optionsSwitch:r=>r.n.checks[4] && !r.bits[56],
    wait:r=>r.bits[54] && !r.bits[57], move:r=>!r.bits[51] || !r.bits[52],
    resume:r=>r.n.checks[5], repeated:r=>r.bits[59], pending:r=>r.bits[60] && !r.bits[61],
  },
});
