import assert from "node:assert/strict";
import { deflateSync, deflateRawSync, inflateSync, gzipSync, gunzipSync } from "node:zlib";
import { compare } from "../http.mjs";

const decimal = s=>/^\d+$/.test(s)?String(BigInt(s)):null;
function lengths(r) {
  const b=r.bits, xs=r.lengths, value=decimal(r.declared);
  const provided=r.declared!==null;
  const read=[0,1,2].map(p=>{
    if (p===0) return xs.length===1?decimal(xs[0]):null;
    if (xs.some(x=>/^[ \t]|[ \t]$/.test(x))) return null;
    const slots=xs.join(",").split(",").map(x=>x.trim());
    const digits=slots.filter(Boolean);
    if (!digits.length || slots.length-digits.length>(p===1?0:r.budget)) return null;
    const ns=digits.map(decimal);
    return new Set(ns).size===1?ns[0]:null;
  });
  const forbidden=r.status<200 || r.status===204 || (r.method==="CONNECT" && r.status<300);
  const hypothetical=r.method==="HEAD" || r.status===304;
  const expected=forbidden || (hypothetical && !b[0])?null:r.size;
  return {
    decimal:decimal(r.len),read,send:!provided || value===String(r.size),
    advice:b[1] ? b[3] || provided : b[2] || !provided,
    expected,response:!provided || expected!==null && String(expected)===value,
    recommended:forbidden || hypothetical || b[3] || !b[4] || provided,
    forward:read.slice(0,2).map(n=>!provided ? !xs.length : n!==null && n===value &&
      (!b[0] || n===String(r.size))),
  };
}

function list(raw,match,n=0) {
  if (raw==="") return [[]];
  const xs=raw.split(/[ \t]*,[ \t]*/);
  const members=xs.filter(Boolean);
  return members.every(match) && xs.length-members.length<=n?[members]:[];
}

const lower=s=>s.toLowerCase(), canonical=s=>lower(s).replace(/^x-(gzip|compress)$/,"$1");
function coding(r) {
  const names=list(r.coding,s=>/^[-\w]+$/.test(s));
  const k=canonical(r.code), b=r.bits;
  const mark=s=>({compress:1,deflate:2,gzip:3})[s]??s.length+4;
  const coded=r.applied.map(s=>mark(canonical(s))).reverse().concat(0,r.size);
  const recognized=["compress","gzip","deflate"].includes(k);
  return {
    names,order:!r.fs.length ? !r.applied.length :
      names.some(xs=>xs.map(lower).join(",")===r.applied.map(lower).join(",")),
    preferred:r.applied.every(s=>["compress","deflate","gzip"].includes(lower(s))),
    unsupported:r.applied.some(s=>["br","gzip"].includes(lower(s))),
    reject:!b[16] || r.applied.some(s=>["br","gzip"].includes(lower(s))),
    kind:[k,lower(r.code)],
    stream:[k==="compress",k==="deflate" && b[5],k==="gzip" && b[6],!recognized],
    coded,decoded:b[7]?[0,r.size]:r.applied.length?null:[255],
  };
}

// Check the wire distinction only. The generic coding stack is
// separately exercised by noncommuting reversible fixture transforms.
function compression(r,c) {
  const [key]=c.kind;
  if (!["deflate","gzip"].includes(key)) return;
  const gzip=key==="gzip";
  const bytes=Buffer.from([r.size,0,1,r.size]);
  const input=gzip ? gzipSync(bytes) : (r.bits[5]?deflateSync:deflateRawSync)(bytes);
  if (gzip && !r.bits[6]) input[input.length-8]^=1;
  let output;
  try { output=(gzip?gunzipSync:inflateSync)(input); }
  catch (e) { if (e.code!=="Z_DATA_ERROR") throw e; }
  if (output) assert.deepEqual(output,bytes);
  assert.equal(c.stream[gzip?2:1],!!output);
}

function location(r) {
  const base="http://x/a/b", b=r.bits, same=b[15];
  const valid=!/[ #]|%GG/.test(r.location);
  const uri=valid?new URL(r.location,base).href:null;
  const success=valid && r.status>=200 && r.status<=299;
  const top=Math.max(...r.priority);
  const chosen=r.priority.flatMap((x,i)=>x && x===top?[[i]]:[]);
  const head=r.method==="HEAD" && b[12];
  const source=b[13]?(head?null:["enclosed",[1]]):[head?"head":"selected",[r.size]];
  const meaning=!success?null:uri===base?"current":
    ["GET","HEAD"].includes(r.method)?"negotiated":
    r.status===201 && ["POST","PUT"].includes(r.method) && b[9]?"created":"report";
  return {
    chosen,source,valid,uri,claim:valid?b[10] && b[11]:null,
    trust:valid?success && (same || uri===base):null,meaning,
    save:valid?[r.method,[base,[["Content-Type"],b[14]?uri:null]]]:null,
  };
}

function check(r,a,peer) {
  assert.deepEqual([a.length.decimal!==null,!!a.coding.names.length,a.language.tag,
    !!a.language.names.length,a.location.valid],peer);
  // Only r.tag can introduce a tag other than en or mi. Membership of
  // that tag in the syntax is determined directly by Python abnf.
  const ok=x=>x==="en" || x==="mi" || (x===r.tag && peer[2]);
  const language={tag:peer[2],case:peer[2],names:list(r.raw,ok),
    audience:r.bits[8]?list(r.raw,ok,r.budget):[null]};
  compression(r,a.coding);
  assert.deepEqual(a,{length:lengths(r),coding:coding(r),language,location:location(r)});
  return {l:a.length,c:a.coding,g:a.language,u:a.location};
}

compare("HttpRepresentation",[["Content-Length","len"],["Content-Encoding","coding"],
  ["language-tag","tag"],["Content-Language","raw"],["Content-Location","location"]],check,{
  implementation:"Python abnf 2.5.1, RFC 9110, 5646 and 3986 grammars",
  predicates:{
    digits:r=>r.l.decimal!==null, invalid:r=>r.l.decimal===null,
    encodings:r=>r.c.names[0]?.length>1, badCoding:r=>!r.c.names.length,
    tag:r=>r.g.tag, badTag:r=>!r.g.tag, irregular:r=>r.tag==="I-Klingon",
    private:r=>r.g.tag && r.tag.startsWith("x-"), languages:r=>r.g.names[0]?.length>1,
    badLanguages:r=>!r.g.names.length, absolute:r=>r.u.valid && r.location.startsWith("http"),
    fragment:r=>!r.u.valid && r.location.includes("#"),
  },
},{
  implementation:"Node BigInt, URL and zlib framing/CRC validation",
  predicates:{
    leading:r=>r.len.length>1 && r.len.startsWith("0") && r.l.decimal!==null,
    huge:r=>r.l.decimal?.length>19, zero:r=>r.l.decimal==="0",
    relative:r=>r.u.valid && r.location.startsWith("../"), empty:r=>r.location==="",
    zlib:r=>r.c.stream[1], rawDeflate:r=>r.c.kind[0]==="deflate" && !r.c.stream[1],
    gzip:r=>r.c.stream[2], badCRC:r=>r.c.kind[0]==="gzip" && !r.c.stream[2],
  },
},{
  model:"JavaScript selection, lengths, stack order, intended audience and resolved Content-Location",
  predicates:{
    mismatch:r=>r.lengths.length===2 && r.lengths.every(x=>/^\d+$/.test(x)) && !r.l.read[1],
    combined:r=>r.lengths[0]?.includes(",") && r.l.read[1],
    duplicate:r=>r.lengths.length>1 && r.l.read[1], padded:r=>r.l.read[1] && r.lengths[1] && r.lengths[0]!==r.lengths[1],
    reject:r=>!r.l.read[0] && r.l.read[1], budget:r=>!r.l.read[1] && r.l.read[2],
    forward:r=>!r.l.forward[0] && r.l.forward[1], wrong:r=>r.bits[0] && r.l.read[1]!==null &&
      r.l.read[1]!==String(r.size) && !r.l.forward[1],
    request:r=>!r.l.send, encourage:r=>r.bits[1] && !r.bits[3] && !r.l.advice,
    avoid:r=>!r.bits[1] && !r.l.advice, declared:r=>r.declared && r.l.response,
    head:r=>r.method==="HEAD" && r.l.expected!==null, conditional:r=>r.status===304 && !r.l.response,
    forbidden:r=>[103,204].includes(r.status) && !r.l.response,
    tunnel:r=>r.method==="CONNECT" && r.status===200 && !r.l.response,
    size:r=>!r.l.recommended, transfer:r=>r.bits[3] && r.l.recommended,
    absent:r=>!r.applied.length && !r.fs.length, order:r=>r.applied.length>1 && r.c.order,
    reversed:r=>r.applied.length>1 && r.fs.length===r.applied.length && !r.c.order,
    omitted:r=>r.applied.length && !r.fs.length && !r.c.order,
    reserved:r=>r.applied.includes("identity") && !r.c.preferred,
    unknown:r=>r.code.startsWith("x-") && !r.c.preferred, registered:r=>r.applied.length && r.c.preferred,
    unsupported:r=>r.bits[16] && r.c.unsupported, declined:r=>r.c.unsupported && !r.bits[16], supported:r=>!r.c.reject, alias:r=>r.c.kind[1]==="x-gzip" && r.c.kind[0]==="gzip",
    lzw:r=>r.c.kind[1]==="x-compress" && r.c.stream[0], case:r=>r.code==="Deflate" && r.c.kind[0]==="deflate",
    stack:r=>r.applied.length>1 && r.c.decoded, error:r=>r.c.decoded===null,
    folded:r=>r.g.case && r.tag!==r.tag.toLowerCase(), all:r=>r.g.audience[0]===null,
    multi:r=>r.g.audience[0]?.length>1, tolerance:r=>r.g.audience[0]?.length && !r.g.names.length,
    none:r=>!r.u.chosen.length, ties:r=>r.u.chosen.length>1, best:r=>r.u.chosen.length===1,
    enclosed:r=>r.u.source?.[0]==="enclosed", hypothetical:r=>r.u.source?.[0]==="head",
    selected:r=>r.u.source?.[0]==="selected",
    same:r=>r.u.meaning==="current", different:r=>r.u.meaning && !r.u.trust,
    negotiated:r=>r.u.meaning==="negotiated", created:r=>r.u.meaning==="created",
    report:r=>r.u.meaning==="report", shared:r=>r.u.trust && r.u.meaning!=="current",
    claim:r=>r.u.claim, wrongClaim:r=>r.u.claim===false, stale:r=>r.u.valid && !r.u.meaning,
    history:r=>r.u.save && r.bits[14], transient:r=>r.u.save && !r.bits[14],
    immutable:r=>r.method==="PUT" && r.u.save && r.u.uri!=="http://x/a/b",
  },
});
