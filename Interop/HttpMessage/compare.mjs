import assert from "node:assert/strict";
import { compare } from "../http.mjs";

const months = "Jan Feb Mar Apr May Jun Jul Aug Sep Oct Nov Dec".split(" ");
function utc([y,m,d,h,min,s]) {
  return new Date(Date.UTC(y,m-1,d,h,min,Math.min(59,s)));
}
function format(t) {
  const s = utc(t).toUTCString();
  return t[5]===60 ? s.replace(/59 GMT$/,"60 GMT") : s;
}
function order(a,b) {
  for (let i=0;i<a.length;i++) if (a[i]!==b[i]) return a[i]-b[i];
  return 0;
}
// Parse only the generated vocabulary. Calendar semantics are evaluated
// after the separate comparison against abnf, including invalid dates.
function read(text,now,leap) {
  let m = /^([A-Z][a-z]{2}), (\d\d) ([A-Z][a-z]{2}) (\d{4}) (\d\d):(\d\d):(\d\d) GMT$/.exec(text);
  const imf = !!m;
  if (!m) m = /^(Saturday|Sunday), (\d\d)-([A-Z][a-z]{2})-(\d\d) (\d\d):(\d\d):(\d\d) GMT$/.exec(text);
  if (!m) {
    const a = /^([A-Z][a-z]{2}) ([A-Z][a-z]{2}) ([ \d]\d) (\d\d):(\d\d):(\d\d) (\d{4})$/.exec(text);
    if (!a) return {ts:[],years:[],sender:false};
    m = [text,a[1],a[3],a[2],a[7],a[4],a[5],a[6]];
  }
  const [,wd,day,month,year,h,min,s] = m;
  const t = [+year,months.indexOf(month)+1,+day,+h,+min,+s];
  if (year.length===2) {
    const limit = [now[0]+50,...now.slice(1)];
    while (order(t,limit)<=0) t[0]+=100;
    t[0]-=100;
  }
  const d = utc(t);
  const valid = t[0]>=1900 && d.getUTCDate()===t[2] && d.getUTCMonth()+1===t[1] &&
    d.toUTCString().startsWith(wd.slice(0,3)) && +h<24 && +min<60 &&
    (+s<60 || (leap && !order(t,[2016,12,31,23,59,60])));
  return {ts:valid?[t]:[],years:[t[0]],sender:valid && imf};
}
function dates(r) {
  const b=r.bits, now=[r.year,11,6,8,49,37], {ts,years,sender}=read(r.date,now,b[0]);
  let robust=ts;
  if (b[4] && !ts.length && r.date.endsWith(" +0000"))
    robust=read(r.date.replace(" +0000"," GMT"),now,b[0]).ts;
  const ref=ts[0]??now;
  let receipts=[[null,b[1]?(ts[0]??false):null]];
  if (b[2] && !b[1]) receipts=[[now,b[3]?now:null]];
  else if (b[2] && !ts.length) receipts.push([null,now]);
  const digits=/^\d+$/.test(r.retry), value=read(r.retry,now,b[0]);
  const retry=digits?[[String(BigInt(r.retry)),BigInt(r.retry)<=30n]]:
    value.ts.map(t=>[t,order(t,now)<=0]);
  return {
    syntax:!!years.length,ts,years,imf:format(ref),sender,robust,
    request:!b[1] || sender,origin:b[2] ? b[1] || r.status<200 || r.status>=500 : !b[1],
    sync:!b[2] || b[5], advice:!b[1] || !order(ref,now),receipts,
    retrySyntax:digits || !!value.years.length,retry,
    waiting:r.status===503?"unavailable":r.status>=300 && r.status<400?"minimum":"follow",
  };
}

function versions(r) {
  const b=r.bits, vs=r.versions, v=[r.major,r.minor];
  const choices=vs.filter(([a])=>a<=(r.lim??9)).sort((x,y)=>order(y,x));
  const winner=choices[0]??null;
  const may=vs.some(x=>!order(x,v));
  const eligible=choices.some(x=>!order(x,v));
  const best=Math.max(...vs.filter(([a])=>a===r.major).map(([,m])=>m));
  return {
    parsed:/^\d\.\d$/.test(r.wire)?[r.wire.split(".").map(Number)]:[],
    implicit:[r.major,b[10]?r.minor:0],selected:winner,send:[may,eligible,!!winner && !order(winner,v)],
    lower:vs.map(x=>choices.includes(x) && order(x,winner)<0 && !!r.minor && (b[6] || b[7])),
    fallback:vs.map(([a,m])=>a===r.major && m===best && m<r.minor),
    changes:[b[8],!b[8] && b[9],!b[8] && !b[9]],control:r.major>3?null:r.major===1,
  };
}
function parties(b) {
  const cached=b.slice(20,23).every(Boolean);
  return {
    agent:b.slice(11,16).every(Boolean),
    user:(!b[11] || b[12] || b[13]) && (!b[14] || b[15] || b[16] || !b[17]),
    roles:[0,1,2,b[18]?(b[19]?0:null):1,null],
    relay:b[20] && b[21]!==b[22],cache:[cached,cached,cached,cached,false],
  };
}

function trailers(r) {
  const b=r.bits, names=r.trailers.map(([k])=>k.toLowerCase());
  const allowed=names.map(n=>[!["x-missing","x-other","content-length"].includes(n),
    ["x-single","x-sum","x-other"].includes(n)]);
  const valid=!b[25] || (b[23] && b[24] && allowed.every(([x,y])=>x && y) &&
    names.filter(k=>k==="x-single").length<=1);
  const fields=r.raw?r.raw.split(/, */):[];
  const vs=fields.filter(Boolean);
  const parsed=vs.every(v=>/^[a-zA-Z-]+$/.test(v));
  const list=n=>parsed && fields.length-vs.length<=n?[vs]:[];
  const headers=[["Trailer",r.raw]];
  const plan=!r.plan.length || !!list(0).length && r.plan.every(k=>vs.some(v=>v.toLowerCase()===k.toLowerCase()));
  return {
    sender:list(0),recipient:list(r.minor),valid,allowed,advice:!names.includes("x-single"),
    plan,accept:!b[26] || b.slice(27,30).every(Boolean),
    end:[[headers,[]],[headers,r.trailers],names.every(n=>n==="x-sum")?[[...headers,...r.trailers],[]]:null],
  };
}

function check(r,a,peer) {
  const b=r.bits, data=r.chunks?.flat()??null, n=data?.length??0, s=r.status;
  const kind=m=>m==="CONNECT" && Math.floor(s/100)===2 ? "tunnel":
    m==="HEAD" || s<200 || [204,304].includes(s) ? "none":"stream";
  const valid=m=>kind(m)==="stream"?data!==null && (s!==205 || !n):data===null;
  const req=["unknown","/a","/b"][r.location];
  const resp=kind(r.method)!=="stream"?"absent":
    (r.method==="GET" && ({200:"target",203:"modified",206:"parts"})[s]) ||
    (req==="/a"?"target":req);
  const request=b[33] || r.stream===0 ? 0 : r.stream===1 && b[32]?1:null;
  const method=request===1?"HEAD":r.method;
  const interpret=b[34] && request!==null && valid(method)?[request,kind(method)]:null;
  assert.deepEqual([a.date.syntax,a.date.retrySyntax,!!a.trailer.sender.length],peer);
  assert.deepEqual(a,{
    date:dates(r),versions:versions(r),parties:parties(b),trailer:trailers(r),data,
    method:b[34]?s:r.method,frames:[n>=r.minor,b[35],b[36] && !b[37]],
    kind:kind(r.method),valid:valid(r.method),
    resources:[req,resp].map(k=>[k,k.startsWith("/")?b[38]:!["unknown","absent"].includes(k)]),
    request,obligation:b[30] || b[39] || b[37],abandon:r.n>=32 && !b[34],interpret,
  });
  return {d:a.date,v:a.versions,t:a.trailer,p:a.parties,resp};
}

compare("HttpMessage",[["HTTP-date","date"],["Retry-After","retry"],["Trailer","raw"]],check,{
  implementation:"Python abnf 2.5.1 (HTTP-date, Retry-After, Trailer)",
  predicates:{
    imf:r=>r.d.syntax && r.date.startsWith("Sun,"), rfc850:r=>r.d.syntax && r.date.includes("-"),
    asctime:r=>r.d.syntax && !r.date.includes(","), case:r=>r.date.endsWith("gmt") && !r.d.syntax,
    whitespace:r=>!r.d.syntax && r.date.includes("  "), delay:r=>r.d.retrySyntax && /^\d/.test(r.retry),
    negative:r=>!r.d.retrySyntax && r.retry.startsWith("-"),
    names:r=>r.t.sender[0]?.length>1, badNames:r=>!r.t.sender.length,
  },
},{
  implementation:"Node UTC Date arithmetic, weekday and IMF formatting",
  predicates:{
    generated:r=>r.d.ts.length && r.d.ts[0][5]<60, february:r=>r.d.ts.length && r.date.includes("Feb"),
    calendar:r=>r.d.syntax && !r.d.ts.length && r.date.includes("1900"),
    weekday:r=>!r.d.ts.length && r.date.startsWith("Mon, 06") && r.n<60,
  },
},{
  model:"JavaScript timestamp policies, capability negotiation, roles, framing, correlation and trailer fold",
  predicates:{
    sender:r=>r.d.sender, obsolete:r=>r.d.ts.length && !r.d.sender,
    leap:r=>r.d.ts[0]?.[5]===60, noLeap:r=>!r.bits[0] && r.date.includes("23:59:60"),
    limit:r=>r.year===2044 && r.d.years[0]===2094 && r.date.includes("08:49:37"),
    past:r=>r.year===2044 && r.d.years[0]===1994 && r.date.includes("08:49:38"),
    fallback:r=>!r.d.syntax && r.d.robust.length, strict:r=>!r.bits[4] && r.date.includes("+0000"),
    unsynced:r=>!r.d.sync, stale:r=>!r.d.advice,
    sent:r=>r.bits[1] && r.d.request, omitted:r=>!r.bits[1] && r.d.request,
    required:r=>!r.bits[1] && !r.d.origin, clockless:r=>!r.bits[2] && !r.d.origin,
    optional:r=>r.bits[2] && !r.bits[1] && r.d.origin,
    record:r=>r.d.receipts[0][0] && !r.bits[3], insert:r=>r.d.receipts[0][0] && r.bits[3],
    replace:r=>r.d.receipts.length>1, retained:r=>r.bits[1] && r.bits[2] && r.d.ts.length,
    long:r=>r.d.retry[0]?.[0]?.length>18, elapsed:r=>r.d.retry[0]?.[1],
    absolute:r=>Array.isArray(r.d.retry[0]?.[0]), service:r=>r.d.waiting==="unavailable",
    redirect:r=>r.d.waiting==="minimum",
    syntax:r=>r.v.parsed.length, malformed:r=>!r.v.parsed.length, implied:r=>!r.bits[10] && r.minor>0,
    major:r=>r.v.changes[0], minor:r=>r.v.changes[1], extend:r=>r.v.changes[2],
    high:r=>r.v.selected && r.lim===null && r.versions.length>1, bound:r=>r.v.selected && r.lim!==null,
    prohibited:r=>!r.v.send[0], lower:r=>r.v.lower.some(Boolean), noAttempt:r=>!r.minor && r.versions.length>1,
    compatible:r=>r.v.fallback.some(Boolean), line:r=>r.v.control, pseudo:r=>r.v.control===false,
    same:r=>r.p.agent, shared:r=>!r.p.agent && !r.bits[15],
    log:r=>r.bits[11] && !r.bits[12] && r.p.user, prior:r=>r.bits[14] && r.bits[15] && r.p.user,
    refuse:r=>!r.p.user, gateway:r=>r.p.roles[3]===0, outbound:r=>r.p.roles[3]===1,
    other:r=>r.p.roles[3]===null, blind:r=>r.p.relay, altered:r=>!r.bits[20],
    stored:r=>r.p.cache[0] && !r.p.cache[4], unusable:r=>!r.p.cache[0],
    body:r=>r.a.data?.length>1, none:r=>r.a.data===null, empty:r=>r.a.data?.length===0,
    request:r=>!r.bits[34], response:r=>r.bits[34],
    short:r=>!r.a.frames[0], exact:r=>r.a.data?.length===r.minor,
    end:r=>r.a.frames[1], close:r=>r.a.frames[2], fail:r=>r.bits[36] && r.bits[37],
    head:r=>r.method==="HEAD", interim:r=>r.status<200, silent:r=>[204,304].includes(r.status),
    tunnel:r=>r.a.kind==="tunnel", stream:r=>r.a.kind==="stream" && r.a.valid,
    reset:r=>r.status===205 && r.a.data?.length>0 && !r.a.valid,
    target:r=>r.resp==="target", modified:r=>r.resp==="modified", parts:r=>r.resp==="parts",
    conflict:r=>r.location===2 && r.resp==="target", claim:r=>r.resp==="/b" && !r.bits[38],
    verified:r=>r.location>0 && r.bits[38], unknown:r=>r.resp==="unknown",
    ordered:r=>r.bits[33] && r.a.interpret, identified:r=>r.a.request===1,
    unmatched:r=>r.a.request===null, early:r=>!r.bits[30] && r.a.interpret?.[0]===0,
    continue:r=>!r.a.obligation, stop:r=>!r.bits[30] && r.bits[39], timeout:r=>r.a.abandon,
    separate:r=>r.trailers.length && r.t.end[1][1].length,
    merge:r=>r.trailers.length && r.t.end[2], rejectMerge:r=>!r.t.end[2],
    unframed:r=>r.bits[25] && !(r.bits[23] && r.bits[24]), blocked:r=>r.t.allowed.some(([x])=>!x),
    illegalRepeat:r=>r.t.allowed.some(([,x])=>!x), list:r=>r.t.valid && r.bits[25] && r.trailers.length>1,
    essential:r=>!r.t.advice, advertised:r=>r.plan.length && r.t.plan,
    missing:r=>!r.t.plan, tolerate:r=>!r.t.sender.length && r.t.recipient.length,
    downstream:r=>r.bits[26] && r.bits[27] && !r.t.accept, willing:r=>r.bits[26] && r.t.accept,
  },
});
