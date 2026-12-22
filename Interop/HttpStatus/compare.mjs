import assert from "node:assert/strict";
import { STATUS_CODES } from "node:http";
import { compare } from "../http.mjs";

const heuristic = new Set([200,203,204,206,300,301,308,404,405,410,414,501]);
const methods = ["GET","HEAD","POST","PUT","PATCH"];
const informational = n => 100<=n && n<=199;
const final = n => 200<=n && n<=599;
const success = n => 200<=n && n<=299;
function designation(n) {
  if (n<100 || n>599) return null;
  if (n===305) return "deprecated";
  if ([306,402,418].includes(n)) return "reserved";
  // Contiguous blocks plus three individual newer 4xx definitions.
  const defined = [[100,101],[200,206],[300,308],[400,417],[500,505]].some(
    ([a,z])=>a<=n && n<=z) || [421,422,426].includes(n);
  return defined ? "defined" : "extension";
}

function status(r,s,wire,classes) {
  const n = r.code, b = r.bits;
  assert.deepEqual(s.wire,wire ? [Number(r.digits)] : []);
  const valid = informational(n)||final(n);
  assert.equal(s.valid,valid);
  const group = valid ? Number(String(n)[0]) : null;
  assert.equal(s.class,group);
  if (classes) assert.deepEqual(classes,[1,2,3,4,5].map(k=>s.class===k));
  if (s.use==="defined") assert.ok(STATUS_CODES[n]);
  if (final(n)) assert.equal(new Response(null,{status:n}).ok,s.class===2);
  const use = designation(n);
  assert.equal(s.use,use);
  assert.deepEqual(s.understood,Array(4).fill(valid ? (b[2] ? n : 100*group) : null));
  const last = r.seq.at(-1);
  assert.equal(s.final,final(last) && r.seq.slice(0,-1).every(informational) ? last : null);
  const noStream = informational(n) || n===204 || n===304;
  const absent = noStream || r.method==="HEAD" || (r.method==="CONNECT" && success(n));
  const body = absent ? !b[3] : b[3] && (n!==205 || b[4]);
  assert.deepEqual(s.checks,[
    !valid && b[7],heuristic.has(n),final(n) && b[9] && !b[10] && (heuristic.has(n) ||
      (use==="extension" && b[8])), noStream,body && !(noStream && b[5]),
    !informational(n) || b[6], !informational(n) || b[1] || b[11],informational(n) && !b[1],
    b[14] && (!b[12] || b[13] || b[15]),n!==101 || (b[0] && b[16]),
  ]);
}

function headers(r,h) {
  const full = new Set(r.full), sent = new Set(r.sent), b = r.bits;
  const common = ["Content-Location","dAtE","Vary","ETag","EXPIRES","cache-control"];
  const other = ["Content-Type","Last-Modified","X-Rep"];
  const covers = xs => xs.filter(k=>full.has(k)).every(k=>sent.has(k));
  const noExtra = except => other.filter(k=>k!==except).every(k=>!sent.has(k));
  assert.deepEqual(h.partial,[covers(common) && (b[17]||covers(other)),!b[17]||noExtra("Content-Type")]);
  assert.deepEqual(h.stored,[covers(common),noExtra("Last-Modified")]);
  const validators = ["ETag","Last-Modified"];
  assert.deepEqual(h.validators,[
    !["GET","HEAD"].includes(r.method) || covers(validators),
    b[18] && validators.every(k=>sent.has(k)),b[19] || !validators.some(k=>sent.has(k))]);
}

const table = {GET:"target",HEAD:"metadata",POST:"result",PUT:"action",DELETE:"action",
  OPTIONS:"options",TRACE:"echo",CONNECT:"tunnel"};
function fulfilled(r,x) {
  const b = r.bits;
  assert.equal(x.ok,table[r.method]);
  assert.equal(x.created,b[20] ? (b[22]?"/b":null) : b[21]?"/a":null);
  assert.deepEqual(x.checks,[
    ["CONNECT","HEAD"].includes(r.method) ? !b[31] : b[31] && b[23]===b[30],
    !b[32] || b[33],b[34] && !b[35] && !b[36],b[37] && b[40] && (b[38] || b[39]),
    b[41] && b[42] && b[23],b[24] && b[25],!b[25],
    b[43] && b[26] && b[27] && (!b[28] || b[29]),b[44] && b[27]===b[45],
  ]);
}

function redirect(r,d,peer) {
  const b = r.bits, [n,m] = r.follow;
  const k = {300:"choices",301:"permanent",302:"temporary",303:"indirect",304:"stored",
    307:"temporary",308:"permanent",309:"other",400:null}[n];
  assert.equal(d.kind,k);
  const allowed = n===303 ? ["GET","HEAD"] : (m==="POST" && [301,302].includes(n)) ? [m,"GET"] : [m];
  assert.deepEqual(d.methods,methods.map(v=>allowed.includes(v)));
  if (peer) {
    assert.ok(d.methods[methods.indexOf(peer[0])]);
    assert.deepEqual(peer[1],["x"]);
  }
  if (["temporary","permanent","indirect"].includes(k)) {
    assert.equal(Response.redirect("https://x/b",n).headers.get("Location"),"https://x/b");
  }
  const change = r.next!==m && ["GET","HEAD"].includes(r.next);
  const fields = [["X","a"]];
  if (!b[47]) fields.push(["Authorization","opaque"]);
  if (!change) fields.push(["Content-Type","text/plain"]);
  fields.push(["X","b"]);
  if (!change) fields.push(["X-Body","v"],["Content-Length","5"]);
  assert.deepEqual(d.next,k && allowed.includes(r.next) ?
    {target:"https://x/b",method:r.next,fields,content:change?null:5} : null);
  if (peer && d.next && peer[0]===d.next.method && change) {
    const names = d.next.fields.map(([name])=>name.toLowerCase());
    for (const key of ["content-length","content-type","x"]) {
      assert.equal(names.includes(key),peer[1].includes(key));
    }
  }
  let location = true;
  if (k==="temporary" || k==="permanent") location = b[50];
  if ((k==="choices" || k==="permanent") && b[49]) location = b[50] && b[51];
  assert.deepEqual(d.checks,[
    !!k && b[50],b[54]||b[55],!b[52]||b[56],b[46]&&b[48],
    !!k && (k==="permanent" ? !b[52] : k==="temporary" ? b[52] : true),
    k==="permanent" && b.slice(57,60).every(Boolean), location,
    b[53],m==="HEAD" || b[60],b[61] && b[53],!b[63] && (m!=="GET" || (!b[62] && b[64])),
    m==="HEAD" || !b[52],["GET","HEAD"].includes(r.method) && b[65] && b[66] && !b[67],
    b[63], !b[60]||b[61],
  ]);
  return {change,peer};
}

function check(r,a,[wire,classes,follow]) {
  status(r,a.status,wire,classes);
  headers(r,a.headers);
  fulfilled(r,a.success);
  const info = redirect(r,a.redirect,follow);
  return {wire,classes,...info,s:a.status,h:a.headers,x:a.success,d:a.redirect};
}

compare("HttpStatus",[["@code","digits"],["@status","code"],["@redirect","follow"]],check,{
  implementation:"abnf 2.5.1 using 3DIGIT",
  predicates:{digits:r=>r.wire,malformed:r=>!r.wire,leading:r=>r.wire && r.digits[0]==="0"},
},{
  implementation:"Python http.HTTPStatus classes and urllib.request.HTTPRedirectHandler",
  predicates:{
    interim:r=>r.classes?.[0],ok:r=>r.classes?.[1],redirect:r=>r.classes?.[2],
    client:r=>r.classes?.[3],server:r=>r.classes?.[4],
    moved:r=>r.peer && r.follow[0]===301,found:r=>r.peer && r.follow[0]===302,
    retrieve:r=>r.peer && r.follow[0]===303,keep307:r=>r.peer && r.follow[0]===307,
    keep308:r=>r.peer && r.follow[0]===308,
    discard:r=>r.peer && r.d.next && r.peer[0]===r.next && r.change,
  },
},{
  implementation:"Node HTTP STATUS_CODES and Fetch Response",
  predicates:{
    defined:r=>r.s.use==="defined",success:r=>r.s.class===2,failure:r=>r.s.class>2,
    follow:r=>["temporary","permanent","indirect"].includes(r.d.kind),
  },
},{
  model:"JS status vocabulary, sequence, framing and redirection policy",
  predicates:{
    invalid:r=>!r.s.valid,unknown:r=>r.s.valid && !r.bits[2] && r.code%100,
    known:r=>r.s.valid && r.bits[2], recover:r=>r.s.checks[0],
    complete:r=>r.s.final && r.seq.length>1, multiple:r=>r.s.final && r.seq.length>2,
    incorrect:r=>!r.s.final && r.seq.length>1, empty:r=>!r.seq.length,
    extension:r=>r.s.use==="extension",deprecated:r=>r.code===305,reserved:r=>r.code===306,
    payment:r=>r.code===402,unused:r=>r.code===418,
    ...Object.fromEntries([...heuristic].map(n=>["h"+n,r=>r.code===n && r.s.checks[1]])),
    heuristic:r=>r.s.checks[1],allowed:r=>r.s.checks[2],blocked:r=>r.s.checks[1] && !r.s.checks[2],
    old:r=>!r.s.checks[5],unexpected:r=>r.s.checks[7],forward:r=>!r.s.checks[6],
    requested:r=>r.s.class===1 && r.bits[1] && !r.bits[11],
    content:r=>r.s.class===1 && !r.s.checks[4],continue:r=>r.bits[12] && !r.s.checks[8],
    noExpect:r=>!r.bits[12] && r.s.checks[8],switch:r=>!r.s.checks[9],
    post:r=>r.x.ok==="result",read:r=>r.x.ok==="target",head:r=>r.x.ok==="metadata",
    action:r=>r.x.ok==="action",options:r=>r.x.ok==="options",trace:r=>r.x.ok==="echo",
    tunnel:r=>r.x.ok==="tunnel",zero:r=>r.bits[23] && r.bits[31] && r.x.checks[0],
    prefer:r=>!r.x.checks[1],missing:r=>!r.h.validators[0],pair:r=>r.h.validators[1],
    current:r=>!r.h.validators[2],created:r=>r.x.created==="/b",target:r=>r.x.created==="/a",
    noNew:r=>!r.x.created,accepted:r=>r.x.checks[2],monitor:r=>r.x.checks[3],
    changed:r=>r.x.checks[4],save:r=>r.x.checks[5],reset:r=>r.x.checks[6],
    end204:r=>r.code===204 && !r.s.checks[4],end304:r=>r.code===304 && !r.s.checks[4],
    empty205:r=>r.code===205 && !r.s.checks[4],
    partial:r=>r.x.checks[7],length:r=>r.bits[43] && r.bits[26] && r.bits[27] && !r.x.checks[7],
    inspect:r=>!r.x.checks[8] && r.bits[27],required:r=>!r.h.partial[0],
    minimized:r=>!r.h.partial[1],conditional:r=>!r.h.stored[0],extra:r=>!r.h.stored[1],
    unknownRedirect:r=>r.d.kind==="other" && r.d.checks[0],unsafe:r=>!r.d.checks[1],
    cycle:r=>!r.d.checks[2],review:r=>!r.d.checks[3],
    rebuild:r=>r.d.next,body:r=>r.d.next && r.change,
    permanent:r=>r.d.kind==="permanent" && r.d.checks[4],temporary:r=>r.d.kind==="temporary" && r.d.checks[4],
    edit:r=>r.d.checks[5],location:r=>!r.d.checks[6],choices:r=>r.d.kind==="choices" && r.d.checks[7],
    listed:r=>!r.d.checks[8],automatic:r=>r.d.checks[9],indirect:r=>r.d.checks[10],
    note:r=>!r.d.checks[11],stored:r=>r.d.checks[12],reuse:r=>r.d.checks[13],outbound:r=>!r.d.checks[14],
    postGet:r=>r.follow[1]==="POST" && [301,302].includes(r.follow[0]) && r.d.methods[0],
    preserve:r=>[307,308].includes(r.follow[0]) && r.follow[1]==="POST" && !r.d.methods[0],
  },
});
