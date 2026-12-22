import assert from "node:assert/strict";
import { compare } from "../http.mjs";

// Exact scaling by right padding, independently of Lean's positional proof.
function quality(s) {
  if (!/^(?:0(?:\.\d{0,3})?|1(?:\.0{0,3})?)$/.test(s)) return null;
  const [n,f=""] = s.split(".");
  return Number(n+f.padEnd(3,"0"));
}
function weight(s) {
  const m = s.match(/^[ \t]*;[ \t]*q=(.*)$/i);
  return m ? quality(m[1]) : null;
}

// The generated commas in quoted strings have no following space.
function capability(s) {
  if (s.toLowerCase()==="trailers") return "trailers";
  const [name,...params] = s.split(";");
  if (name.toLowerCase()==="trailers") return null;
  let rank = 1000;
  const ps = [];
  for (const param of params) {
    const [key,value] = param.split("=");
    if (key.trim().toLowerCase()==="q") {
      rank = weight(";"+param);
      if (rank===null) return null;
    } else {
      const text = value.trim();
      ps.push([key.trim().toLowerCase(),text.startsWith('"') ? JSON.parse(text) : text]);
    }
  }
  return [name.trim().toLowerCase(),ps,rank];
}

function transfer(r,t,te,q,w) {
  const n = quality(r.q), rank = weight(r.weight);
  assert.equal(q,n!==null);
  assert.equal(w,rank!==null);
  assert.deepEqual(t.q,q?[n]:[]);
  assert.deepEqual(t.weight,w?[rank]:[]);
  const value = n??1000;
  assert.deepEqual([t.effective,t.accepted,t.preferred],[value,value>0,value>500]);
  assert.equal(t.syntax,te);
  assert.equal(t.send,te && r.bits[0] && !/\s=|=\s/.test(r.te));
  const entries = te && r.te ? r.te.split(", ").map(capability) : [];
  const interpreted = te && !entries.includes(null);
  assert.deepEqual(t.te,interpreted ? [entries] : []);
  assert.equal(t.retains,interpreted && entries.includes("trailers"));
}

function expectations(r,e,valid) {
  const b = r.bits;
  const final = r.status>=200 && r.status<600;
  const members = r.expect ? r.expect.toLowerCase().split(",").map(s=>s.trim()) : [];
  const ask = members.includes("100-continue");
  const rejectable = members.some(s=>s!=="100-continue");
  const active = ask && r.version>0;
  const trigger = active && b[4] && b[5];
  const skip = b[6] || !b[5];
  const now = !trigger || (b[1] && final);
  assert.deepEqual(e.steps, valid ? [[
    ask,rejectable,ask ? b[5] : b[2],b[2]||b[3],r.status!==417 || !ask || b[7],active,trigger,skip,
    true,now,!trigger||skip,!trigger,now,true,!trigger||b[9],!trigger,
  ]] : []);
  assert.equal(e.finish,!b[10] || !b[11] || b[12] || (b[1] && final));
  assert.equal(e.notice,!final || b[13] || b[14]);
}

function products(raw) {
  const products = raw.split(/\s+/).map(part => {
    if (part.startsWith("(")) return part;
    const [name,v] = part.split("/");
    return [name,v??null];
  });
  const list = products.filter(Array.isArray);
  const ranks = list.map(([p])=>p==="a" ? 2 : 1);
  return {products,checks:[
    ranks.join("")===ranks.toSorted().reverse().join(""),
    !list.some(([p])=>p==="Ad"),
    !list.some(([p,v])=>p==="x" || (v && /\D/.test(v))),
    list.every(([,v])=>!v || v.length<=1) && list.filter(([p])=>p!=="a").length<=1,
  ]};
}

function identity(r,i,mail,agent,server) {
  const b = r.bits;
  // Obsolete forms in this generator are an initial route, white space
  // around dot, dot in a display name and quoted-pair in a domain literal.
  const modern = mail && !/<@| \. |\.\s.*<|\[.*\\/.test(r.from);
  assert.deepEqual(i.mail,[mail,modern,!b[15]||b[16],!b[17]||(b[15]&&b[18]&&modern),!b[19]&&!b[20]]);
  assert.deepEqual(i.agent,agent?[products(r.agent)]:[]);
  assert.deepEqual(i.server,server?[products(r.server)]:[]);
  assert.deepEqual(i.send,[b[21]||agent,true]);
}

function references(r,x,ref,loc) {
  const b = r.bits;
  const base = "https://t/a/b";
  assert.equal(x.referer,ref);
  assert.equal(x.location,loc);
  // WHATWG URL normalizes a missing path and erases empty userinfo.
  // Compare the RFC 3986 spelling for that input in the model instead.
  const emptyUser = r.referer.startsWith("//@");
  const uri = emptyUser ? "https:"+r.referer : ref ? new URL(r.referer,base).href : null;
  assert.equal(x.uri,uri);
  const clean = ref && !r.referer.includes("@");
  const sent = b[22];
  assert.deepEqual(x.checks,[
    clean,!sent || (clean && (b[23]||r.referer==="about:blank") && !(b[24]&&b[26]&&!b[25])),
    !sent || !b[24] || b[27] || b[28],
    b[29] && b[30] && b[31] && b[32] && !b[33] && !b[34],
    !(b[29] && b[30] && !sent),
  ]);
  const redirect = Math.trunc(r.status/100)===3;
  assert.equal(x.role,redirect ? "redirect" : r.status===201 ? "created" : "other");
  assert.equal(x.field,b[35]===b[36] ? null : b[36] ? "/x" : loc ? r.location : null);
  const target = loc ? new URL(r.location,base).href : null;
  const inherit = loc && redirect && !r.location.includes("#") && r.original!==null;
  assert.equal(x.resolved,inherit ? target+"#"+r.original : target);
  assert.equal(x.specific,loc ? (r.status!==201 || !target.includes("#")) : null);
  return {inherit,emptyUser};
}

function check(r,a,[expect,mail,ref,loc,te,agent,server,q,w]) {
  transfer(r,a.transfer,te,q,w);
  expectations(r,a.expect,expect);
  identity(r,a.identifies,mail,agent,server);
  const extra = references(r,a.references,ref,loc);
  return {...extra,e:a.expect.steps[0],t:a.transfer,x:a.references,i:a.identifies,
    valid:expect,mail,ref,loc,teOk:te,ua:agent,software:server,qOk:q,weighted:w};
}

compare("HttpContext",[["Expect","expect"],["From","from"],["Referer","referer"],["Location","location"],["TE","te"],["User-Agent","agent"],["Server","server"],["qvalue","q"],["weight","weight"]],check,{
  implementation:"abnf 2.5.1 RFC 9110 and imported mail/URI productions",
  predicates:{
    expect:r=>r.valid && r.expect, badExpect:r=>!r.valid,
    mailbox:r=>r.mail,badMailbox:r=>!r.mail,
    agent:r=>r.ua, badAgent:r=>!r.ua, server:r=>r.software, badServer:r=>!r.software,
    te:r=>r.teOk && r.te, badTe:r=>!r.teOk,
    referer:r=>r.ref, badReferer:r=>!r.ref, location:r=>r.loc,badLocation:r=>!r.loc,
    qvalue:r=>r.qOk, badQuality:r=>!r.qOk, weight:r=>r.weighted, badWeight:r=>!r.weighted,
  },
},{
  implementation:"Node URL on shared HTTP reference resolution cases",
  predicates:{
    source:r=>r.ref && !r.emptyUser && r.referer.includes("/"),
    relative:r=>r.loc && r.location.startsWith(".."), absolute:r=>r.loc && r.location.startsWith("https:"),
  },
},{
  model:"JS timing decisions, software, privacy, integer quality and transfer capabilities",
  predicates:{
    zero:r=>r.t.effective===0,least:r=>r.t.effective===1,top:r=>r.t.q[0]===1000,
    order:r=>r.t.preferred && r.t.effective<1000, omitted:r=>r.te==="gzip" || r.te==="trailers, gzip",
    precision:r=>r.q==="0.1234" && !r.qOk, htab:r=>r.weight.includes("\t") && r.weighted,
    trailers:r=>r.t.retains, ranked:r=>r.t.te[0]?.some(c=>Array.isArray(c) && c[2]!==1000),
    bws:r=>r.teOk && r.bits[0] && !r.t.send, quoted:r=>r.te.includes('"') && r.t.te.length,
    nominate:r=>r.t.send, absent:r=>r.teOk && !r.bits[0], ambiguous:r=>r.teOk && !r.t.te.length,
    asked:r=>r.e?.[0], other:r=>r.e?.[1], noContent:r=>r.e?.[0] && !r.e[2],
    noExpect:r=>r.e && !r.e[0] && !r.e[2], early:r=>r.e?.[0] && r.bits[2],
    indefinite:r=>r.e?.[0] && !r.e[3], retry:r=>r.e?.[4]===false,
    old:r=>r.e?.[0] && !r.e[5], ready:r=>r.e?.[6], omit:r=>r.e?.[6] && r.e[7],
    now:r=>r.e?.[6] && r.e[9], continue:r=>r.e?.[6] && r.e[8] && !r.e[9],
    wait:r=>r.e?.[11]===false, proxy:r=>r.e?.[13] && !r.e[15], legacy:r=>r.e?.[6] && r.e[14],
    finish:r=>!r.a.expect.finish,closed:r=>r.bits[10] && r.bits[11] && r.bits[12], signal:r=>!r.a.expect.notice,
    modern:r=>r.i.mail[1], obsolete:r=>r.mail && !r.i.mail[1], configured:r=>!r.i.mail[2],
    robot:r=>r.bits[17] && r.i.mail[3], auth:r=>!r.i.mail[4],
    product:r=>r.i.agent[0]?.products.length>1, comment:r=>r.ua && r.agent.includes("("),
    advertise:r=>r.i.agent[0]?.checks[1]===false, version:r=>r.i.agent[0]?.checks[2]===false,
    orderProduct:r=>r.i.agent[0]?.checks[0]===false, detail:r=>r.i.agent[0]?.checks[3]===false,
    limit:r=>r.i.server[0]?.checks[3]===false, disabled:r=>!r.ua && r.bits[21] && r.i.send[0],
    optional:r=>!r.software && r.i.send[1], forbidden:r=>r.ref && !r.x.checks[0],
    blank:r=>!r.bits[23] && r.referer==="about:blank" && r.bits[22] && r.x.checks[1],
    downgrade:r=>r.bits[22] && r.bits[24] && !r.bits[25] && r.bits[26] && !r.x.checks[1],
    cross:r=>!r.x.checks[2], truncate:r=>r.x.checks[3], port:r=>!r.bits[31] && !r.x.checks[4],
    emptyUser:r=>r.emptyUser, created:r=>r.x.role==="created", redirect:r=>r.x.role==="redirect",
    fragment:r=>r.inherit && r.original, empty:r=>r.location.endsWith("#") && r.x.role==="redirect",
    inappropriate:r=>r.x.specific===false, comma:r=>r.x.field==="a,b", duplicate:r=>r.bits[35] && r.bits[36],
  },
});
