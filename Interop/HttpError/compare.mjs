import assert from "node:assert/strict";
import { STATUS_CODES } from "node:http";
import { compare } from "../http.mjs";

const codes = [400,401,403,404,405,406,407,408,409,410,411,412,413,414,415,416,417,421,
  422,426,500,501,502,503,504,505];

function check(r,a,[allow,length,upgrade]) {
  const n = r.size, max = r.limit, f = r.fault, b = r.retry;
  assert.deepEqual(a.allow,allow ? [r.allow ? r.allow.split(", ") : []] : []);
  assert.equal(a.length,length?String(BigInt(r.length)):null);
  assert.equal(a.upgrade,upgrade);
  const methods = new Set(r.allowed);
  const supplied = new Set(a.allow[0]);
  assert.equal(a.allow405,b[0] && allow && methods.isSubsetOf(supplied) && supplied.isSubsetOf(methods));
  const alternatives = upgrade && !!r.upgrade;
  const failed = [
    f[0]&&!f[1],!f[2]&&!f[3],f[4]&&!f[5],!f[6]||!f[7],
    f[8]&&!methods.has(r.method),!f[9]&&!f[10],f[11],
    !f[12]&&n>=max,n!==max&&!f[13],!f[6]&&f[14],!length&&f[15],
    !(f[2]&&f[3]),n>max,n+1>max,!f[16],!f[17]||f[18],
    !f[19]||!f[20],r.role!==2&&!(f[21]&&f[22]),f[16]&&f[23]&&!f[1],
    !f[0]&&alternatives,f[4]&&!f[3],![r.method,"GET"].every(m=>methods.has(m)),
    r.role!==0&&!f[9],f[10]||f[11],r.role!==0&&!f[12],r.major>2,
  ];
  assert.deepEqual(a.explain,codes.map((code,i)=>failed[i]?code:null));
  for (const code of a.explain) if (code!==null) {
    assert.ok(STATUS_CODES[code]);
    assert.equal(new Response(null,{status:code}).ok,false);
  }
  const change = !(b[1] && b[2]), head = r.method==="HEAD";
  assert.deepEqual(a.origin,[b[4],b[3]&&change]);
  assert.deepEqual(a.proxy,[b[5],!b[3]&&change]);
  assert.deepEqual(a.checks,[
    head || (b[14]&&b[7]), !b[15]||b[16],n===0||!b[17]||!b[15]||b[16],
    !b[18]||change, r.role===0&&b[19],b[20]&&(b[21]||b[6]),head||b[22],
    b[23]&&a.length===String(n),b[24],!b[24],!b[25]||b[26],
    r.format===1||!b[7],r.format!==1||b[7],r.format===0&&b[10],
    !b[27]||(b[11]&&b[12]),b[6],head||(b[14]&&(!alternatives||b[13])),head||b[10],
  ]);
  assert.equal(a.absence,b[8]&&b[9]?410:404);
  return {allow,length,upgrade,cs:a.checks,codes:a.explain};
}

const causes = Object.fromEntries(codes.map(n=>["s"+n,r=>r.codes.includes(n)]));
compare("HttpError",[["Allow","allow"],["Content-Length","length"],["Upgrade","upgrade"]],check,{
  implementation:"abnf 2.5.1 RFC 9110 fields",
  predicates:{
    allow:r=>r.allow, badAllow:r=>!r.allow, length:r=>r.length, badLength:r=>!r.length,
    upgrade:r=>r.upgrade, badUpgrade:r=>!r.upgrade,
  },
},{
  implementation:"Node HTTP STATUS_CODES and Fetch Response on emitted error codes",
  predicates:{
    client:r=>r.codes.some(n=>n>=400 && n<500), server:r=>r.codes.some(n=>n>=500),
  },
},{
  model:"JS failure witnesses, roles, response field obligations and retry constraints",
  predicates:{...causes,
    noCause:r=>r.codes.includes(null),explain:r=>!r.cs[0],head:r=>r.method==="HEAD"&&r.cs[0],
    display:r=>!r.cs[1],challenge:r=>!r.a.origin[0],origin:r=>r.a.origin[1],again:r=>!r.cs[2],
    forbidden:r=>!r.cs[3],conceal:r=>r.cs[4],unknown:r=>!r.retry[8]&&r.a.absence===404,
    gone:r=>r.a.absence===410,advertise:r=>r.a.allow405,wrong:r=>!r.a.allow405,
    choices:r=>!r.cs[17],proxyChallenge:r=>!r.a.proxy[0],proxy:r=>r.a.proxy[1],
    fresh:r=>!r.retry[21] && r.cs[5],timeout:r=>r.retry[20] && !r.cs[5],
    conflict:r=>!r.cs[6],retry:r=>r.cs[7],mismatch:r=>r.length&&r.retry[23]&&!r.cs[7],
    stop:r=>r.cs[8],close:r=>r.cs[9],temporary:r=>!r.cs[10],prohibited:r=>!r.cs[11],
    coding:r=>!r.cs[12],media:r=>r.cs[13],bytes:r=>r.retry[27] && r.cs[14],
    omit:r=>!r.cs[14],refuse:r=>r.role===2 && !r.codes.includes(421),
    nonIdempotent:r=>r.method==="POST" && r.cs[15],same:r=>!r.cs[15],
    protocols:r=>!r.cs[16],version:r=>r.major===1&&!r.codes.includes(505),
  },
});
