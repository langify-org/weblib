import assert from "node:assert/strict";
import { METHODS } from "node:http";
import { compare } from "../http.mjs";

const table = [
  // name, safe, idempotent, caching defined
  ["GET",1,1,1],["HEAD",1,1,1],["POST",0,0,1],["PUT",0,1,0],
  ["DELETE",0,1,0],["CONNECT",0,0,0],["OPTIONS",1,1,0],["TRACE",1,1,0],
];
const success = n=>n>=200 && n<300;
function methods(r) {
  const b=r.bits, idx=table.findIndex(([m])=>m===r.method);
  const known=idx>=0, implemented=known && b[Math.min(idx,2)];
  const all=table.map(([name,s,i,c])=>{
    const safe=!!s, idem=!!i;
    const proxy=!b[11] || idem || b[12], advice=!b[14] && (idem || b[12] || b[13]);
    const store=!!c && b[4] && b[5] && (name!=="POST" || b[7] && b[8]);
    const reuse=store && b[3] && b[6];
    const before=b[10]?r.cap:null;
    function apply(n) {
      if (name==="PUT") return r.n;
      if (name==="DELETE") return null;
      if (name==="POST") return (before??0)+n*(r.n+1);
      return before;
    }
    return {name,safe,idem,once:apply(1),repeat:apply(r.sent+1),
      retry:[proxy,advice,proxy && advice && b[15] && !b[16]],
      action:!safe || !b[17] || !b[18],ui:!b[19] || b[20] && (safe || b[21]),
      cache:[!!c,store,reuse && name!=="HEAD",reuse,false,
        b[3] && success(r.status) && ["PUT","DELETE"].includes(name)],
    };
  });
  return {standard:known?r.method:null,known,general:b[0] && b[1],
    special:r.current.every(n=>table.some(([m])=>m===n)),
    suggest:!implemented?501:r.current.includes(r.method)?null:405,
    extension:b[22] && b[23],all};
}

function actions(r) {
  const b=r.bits, m=r.method, s=r.status;
  const restricted=["GET","HEAD","DELETE"].includes(m);
  const created=s===201 && b[24] && b[25] && b[26] && (!b[29] || b[27]);
  return {
    complete:m==="GET"?[true,[r.n%256]]:m==="HEAD"?[false,null]:null,
    head:b[30] && (b[31] || b[39]) && !b[32],
    unchanged:!restricted || !b[24] || b[25],
    advice:!restricted || !b[40] || b[41] && b[42],
    private:!restricted || !b[43],
    post:[![206,304,416].includes(s),!b[28] || created,!b[24] || b[25] && b[44]],
    put:[b[10]?[200,204].includes(s):s===201,s===409 || b[45] && s===415,
      b[37] && b[38],!b[35] || b[36] && !b[46] && b[47],
      !b[48] || m==="POST",!b[49] || s===307],
    constraints:[false,b[50],b[50] && b[33],b[50] && b[34] && s>=400],
    delete:!b[33]?202:b[34]?200:204,
  };
}
function tunnel(r) {
  const b=r.bits, n=Number(/^(?:h|\[::1\]):(\d+)$/.exec(r.target)?.[1]);
  const port=n>0 && n<=65535?n:null, switchNow=success(r.status);
  const bytes=[r.n%256,1,2];
  const fields=[...(b[51]?["Content-Length"]:[]),...(b[52]?["Transfer-Encoding"]:[])];
  return {
    port,handles:[!!port && (b[54] || b[56]),!!port && b[54] && b[55],r.status>=400],
    safe:r.target==="h:25" || n===80 || n===443,
    valid:!switchNow || !fields.length,ignore:[switchNow,switchNow?[]:fields],
    events:r.sent>3?null:[["send",[b[53],bytes]],"close",["drop",[bytes.slice(r.sent),[4]]]],
  };
}

function diagnostic(r,validAllow) {
  const b=r.bits, depth=/^\d+$/.test(r.depth)?String(BigInt(r.depth)):null;
  const next=depth===null?null:depth==="0"?false:String(BigInt(depth)-1n>BigInt(r.cap)?BigInt(r.cap):BigInt(depth)-1n);
  const xs=r.allow?r.allow.split(/, */):[];
  const advertise=b[57] && validAllow && new Set(xs).size===new Set(r.current).size &&
    xs.every(x=>r.current.includes(x));
  const sensitive=k=>k==="Cookie" || k==="Authorization";
  const safe=r.names.filter(k=>!sensitive(k) && !(b[61] && k==="X"));
  return {
    allow:validAllow?[xs]:[],advertise,response:b[57]?advertise:r.status!==405,
    forwards:!b[57] || b[62],depth,steps:[next,next,depth],target:b[54]?true:b[55]?false:null,
    features:b[57] && r.names.includes("X"),
    content:[!b[40] || b[58] && b[59] && r.media.toLowerCase()==="text/plain",!b[40],!b[40]],
    final:b[63] || depth==="0",producer:!b[40] && !b[60] && !r.names.some(sensitive),
    report:[200,[safe,[]]],
  };
}
function check(r,a,peer) {
  const d=a.diagnostic;
  assert.deepEqual([a.token,!!d.allow.length,d.depth!==null,a.host],peer);
  // The generator's extension and case variants are outside METHODS.
  // The comparison is restricted to this vocabulary, not all Node methods.
  assert.equal(a.methods.standard,METHODS.includes(r.method)?r.method:null);
  assert.deepEqual(a,{token:peer[0],host:peer[3],methods:methods(r),actions:actions(r),
    tunnel:tunnel(r),diagnostic:diagnostic(r,peer[1])});
  return {m:a.methods,x:a.actions,t:a.tunnel,d,verbs:Object.fromEntries(a.methods.all.map(p=>[p.name,p]))};
}

compare("HttpMethods",[["method","method"],["Allow","allow"],["Max-Forwards","depth"],["Host","target"]],check,{
  implementation:"Python abnf 2.5.1 (method, Allow, Max-Forwards and Host)",
  predicates:{
    method:r=>r.a.token, invalid:r=>!r.a.token, allow:r=>r.d.allow.length && r.allow.length,
    empty:r=>!r.allow, malformed:r=>!r.d.allow.length,
    numeric:r=>r.d.depth!==null, badDepth:r=>r.d.depth===null, host:r=>r.a.host, badHost:r=>!r.a.host,
  },
},{
  implementation:"Node HTTP METHODS within the generated vocabulary",
  predicates:{
    standard:r=>!!r.m.standard, differs:r=>["get","Get","Put"].includes(r.method),
    extension:r=>r.method.startsWith("X-"),
  },
},{
  model:"JavaScript method table, intended resource transitions, forwarding, caches and service policies",
  predicates:{
    required:r=>r.m.general, missing:r=>!r.m.general, specialized:r=>!r.m.special,
    unknown:r=>!r.m.known && r.m.suggest===501, unimplemented:r=>r.m.known && r.m.suggest===501,
    forbidden:r=>r.m.suggest===405, permitted:r=>!r.m.suggest,
    safe:r=>r.m.standard && r.verbs[r.method].safe, unsafe:r=>r.m.standard && !r.verbs[r.method].safe,
    disable:r=>!r.verbs.GET.action, distinguish:r=>!r.verbs.POST.ui,
    readOnly:r=>r.verbs.GET.once===r.verbs.GET.repeat && r.sent && r.bits[10],
    replace:r=>r.verbs.PUT.once!==r.verbs.GET.once && r.sent, remove:r=>r.bits[10] && !r.verbs.DELETE.once,
    process:r=>r.verbs.POST.once!==r.verbs.POST.repeat, retry:r=>r.verbs.PUT.retry[2],
    proxy:r=>!r.verbs.POST.retry[0], unapplied:r=>!r.bits[12] && r.bits[13] && r.verbs.POST.retry[2],
    proven:r=>r.bits[12] && r.verbs.POST.retry[2], again:r=>r.bits[14] && !r.verbs.GET.retry[1],
    extensionCache:r=>r.m.extension, unspecified:r=>r.bits[22] && !r.m.extension,
    cache:r=>r.verbs.GET.cache[2], restricted:r=>!r.verbs.GET.cache[1],
    headCache:r=>r.verbs.HEAD.cache[3] && !r.verbs.HEAD.cache[2],
    postCache:r=>r.verbs.POST.cache[2] && !r.verbs.POST.cache[4],
    stale:r=>r.verbs.GET.cache[1] && !r.verbs.POST.cache[1],
    invalidated:r=>r.verbs.DELETE.cache[5] && r.verbs.PUT.cache[5],
    other:r=>!r.bits[3] && success(r.status),
    noCache:r=>r.verbs.GET.cache[1] && ["DELETE","PUT","TRACE","OPTIONS","CONNECT"].includes(r.method) &&
      !r.verbs[r.method].cache[1],
    get:r=>r.x.complete?.[0], head:r=>r.x.complete?.[0]===false,
    late:r=>r.x.head && !r.bits[31], changed:r=>!r.x.head && r.bits[32],
    retarget:r=>!r.x.unchanged, direct:r=>r.bits[40] && r.bits[41] && r.bits[42] && ["GET","HEAD","DELETE"].includes(r.method),
    content:r=>!r.x.advice, private:r=>!r.x.private,
    excluded:r=>!r.x.post[0], created:r=>r.bits[28] && r.x.post[1],
    badReport:r=>!r.x.post[1] && r.status===201, seeOther:r=>r.bits[24] && r.x.post[2],
    new:r=>!r.bits[10] && r.x.put[0], existing:r=>r.bits[10] && r.x.put[0],
    conflict:r=>r.x.put[1], unknownFields:r=>!r.x.put[2],
    transformed:r=>r.bits[35] && r.bits[46] && !r.x.put[3], validator:r=>r.bits[35] && r.x.put[3],
    different:r=>r.bits[35] && !r.bits[36] && !r.x.put[3],
    chooseTarget:r=>!r.x.put[4], redirect:r=>r.bits[49] && r.x.put[5], wrongStatus:r=>!r.x.put[5],
    check:r=>!r.bits[50], transform:r=>r.x.constraints[1], configure:r=>r.x.constraints[2],
    explain:r=>r.x.constraints[3], pending:r=>r.x.delete===202, done:r=>r.x.delete===204, report:r=>r.x.delete===200,
    noPort:r=>r.target==="h", emptyPort:r=>r.target==="h:", invalidPort:r=>r.target==="h:65536",
    tunnel:r=>r.t.port!==null, directTunnel:r=>r.t.handles[0], proxyTunnel:r=>r.t.handles[1],
    origin:r=>!r.bits[54] && r.t.handles[0], deny:r=>!r.t.port && r.t.handles[2],
    restrictedPort:r=>r.t.port && !r.t.safe, configured:r=>r.target==="h:25" && r.t.safe,
    switch:r=>r.t.ignore[0] && !r.t.valid, failed:r=>!r.t.ignore[0] && r.t.ignore[1].length,
    close:r=>r.t.events && r.sent===3, drop:r=>r.t.events && r.sent<3, excess:r=>!r.t.events,
    methods:r=>r.d.advertise && r.current.length, disabled:r=>r.d.advertise && !r.current.length,
    must:r=>!r.bits[57] && r.status===405, optional:r=>!r.bits[57] && r.d.response,
    modified:r=>!r.d.forwards, zero:r=>r.d.depth==="0", decrement:r=>r.d.depth==="1",
    limit:r=>r.d.depth?.length>19, absent:r=>!r.depth && r.d.steps[1]===null,
    ignored:r=>r.d.depth && r.d.steps[2]!==r.d.steps[0],
    star:r=>r.d.target===true, resource:r=>r.d.target===false, features:r=>r.d.features,
    type:r=>r.bits[40] && r.d.content[0], badType:r=>!r.d.content[0],
    final:r=>r.d.final && !r.bits[63], body:r=>!r.d.content[1] && !r.d.content[2],
    sensitive:r=>!r.bits[40] && !r.d.producer, safeRequest:r=>r.d.producer,
    via:r=>r.d.report[1][0].includes("Via"), redact:r=>r.d.report[1][0].length<r.names.length,
  },
});
