import assert from "node:assert/strict";
import { isIP } from "node:net";
import { compare } from "../http.mjs";

// Independent splitting for the generated alphabet. Full acceptance of
// the target syntaxes is separately checked by the external RFC grammars.
function authority(text) {
  const m = /^(user:pw@|@)?(\[(?!::::\])[a-zA-Z0-9:.]+\]|[-a-zA-Z0-9.]*)(?::(\d*))?$/.exec(text);
  return m && {user:m[1]??"",host:m[2],port:m[3]??null};
}
function parse(text) {
  const m = /^(https?):\/\/([^/?#]*)([^?#]*)(.*)$/i.exec(text);
  if (!m || / |%xx/.test(text)) return null;
  const a = authority(m[2]);
  if (!a) return null;
  const scheme = m[1].toLowerCase(), host = a.host.toLowerCase();
  const std = scheme === "https" ? 443n : 80n, port = a.port ? BigInt(a.port) : std;
  const clean = s => s.replace("%7e","~").replace("%41","A").replace("%2f","%2F");
  const base = scheme+"://"+a.user+host, path = clean(m[3]).replace("/a/../b","/b");
  const rest = clean(m[4]), explicit = a.port === null ? "" : ":"+a.port;
  return {
    host, user:a.user, port, std, path, origin:[scheme,host,port.toString()],
    syntax:base+explicit+path+rest,
    key:m => base+(port === std ? "" : explicit)+(path || (m === "OPTIONS" ? "" : "/"))+rest,
  };
}

function resolve(ref) {
  const path = ref.split("#")[0];
  const base = "http://base.example";
  if (path.includes("%zz")) return null;
  if (path.startsWith("//")) return "http:"+path;
  if (path.startsWith("other:")) return path;
  if (!path) return base+"/a/b?z";
  if (path.startsWith("?")) return base+"/a/b"+path;
  if (path.startsWith("/")) return base+path.replace("/x/../","/");
  return base+("/a/"+path).replace("/a/../","/");
}

function check(r,a,peer) {
  const b = r.bits, packed = peer.at(-1);
  // abnf 2.5.1 commits to an IPv4 *prefix* of some registered
  // names. Keep testing its rejection and use our separate recognizer
  // only on those hosts. See the 0.0.0.01 regression in examples.
  const prefix = /192\.0\.2\.0\d+/;
  const affectedUri = prefix.test(r.raw), affectedHost = prefix.test(r.authority);
  const syntax = peer.slice(0,-1);
  const addr = parse(r.raw), alt = parse(r.other), ok = !!addr?.host;
  if (affectedUri) {
    assert.deepEqual(peer.slice(2,4),[false,false]);
    syntax[2] = !!addr && !r.raw.includes("#") && addr.origin[0] === "http";
    syntax[3] = !!addr && !r.raw.includes("#") && addr.origin[0] === "https";
  }
  if (affectedHost) {
    assert.equal(peer[4],false);
    const h = authority(r.authority);
    syntax[4] = !!h && !h.user;
  }
  const legal = ok && !addr.user;
  const hasPair = !!addr && !!alt;
  const same = !hasPair ? null : ok && alt.host ?
    [r.raw === r.other,addr.syntax === alt.syntax,addr.key(r.method) === alt.key(r.method)] :
    [null,null,null];
  const target = resolve(r.ref);
  // WHATWG host canonicalization and RFC 3986 differ. Use URL only
  // for hierarchical relative-path references with an unchanged base.
  const url = target && !/^\/\/|^other:/.test(r.ref);
  if (url) assert.equal(a.target,new URL(r.ref,"http://base.example/a/b?z").href.split("#")[0]);
  const h = authority(r.authority);
  const good = h && !h.user, tunnel = good && h.host && h.port ? BigInt(h.port).toString() : null;
  const hs = r.headers.filter(([k]) => k.toLowerCase()==="host");
  const supplied = hs.length === 1 && hs[0][1] === r.authority;
  const source = !!good && (r.pseudo === null ? supplied :
    r.pseudo === r.authority && (!hs.length || supplied));
  assert.equal(!!packed,!!isIP(r.host.replace(/[[\]]/g,"")));
  const id = packed ?? (r.host && !r.host.startsWith("[") ? r.host.toLowerCase() : null);
  const verified = b[7] && (packed ? b[0] : !!id && b[1]);
  const mayProceed = verified || !b[6] || (b[2] && b[3]);
  const policy = b[2] ? mayProceed : b[5] && (verified || !b[4] || b[20]);
  const secure = b.slice(9,13).every(Boolean), admissible = b[8] || secure;
  const addressed = !!id && b[0], direct = b[9] && b[14] && b[15] && addressed;
  const auth = b[8] ? direct : secure && (r.major === 1 ? b[13] : b[16] || b[17]);
  assert.deepEqual(a,{
    syntax, capacity:r.limit >= 8000 && b[22], target,
    checks:addr && [ok,legal,legal,ok], origin:ok ? addr.origin : null,
    normal:ok ? addr.key(r.method) : null, same,
    distinct:hasPair ? !b[18] || !same.includes(true) : null,
    host:good ? [h.host,h.port] : null,tunnel,
    usage:[source,!hs.length || r.headers[0] === hs[0],r.method === "OPTIONS",
      r.method === "CONNECT" && tunnel!==null,!!target && r.method !== "CONNECT"],
    service:{
      id, verify:[verified,b[19],policy,mayProceed],
      origin:[secure,admissible,!b[21] || !b[22] || secure,addressed,direct,auth,
        b[18] && r.code >= 200 && r.code < 600 && admissible && (auth || b[23]),
        b[0] || b[1],b[24] || b[22] && admissible],
    },
  });
  return {affectedUri,affectedHost,addr,url,packed,secure,direct,auth,admissible,policy,supplied};
}

compare("HttpTarget",[["absolute-path","path"],["partial-URI","ref"],["http-URI","raw"],
  ["https-URI","raw"],["Host","authority"],["@packed","host"]],check,{
  implementation:"Python abnf 2.5.1 (RFC 9110 and RFC 3986)",
  predicates:{
    double:r=>r.path.startsWith("//") && r.a.syntax[0], badPath:r=>!r.a.syntax[0],
    partial:r=>r.a.syntax[1], badPartial:r=>!r.a.syntax[1],
    http:r=>!r.affectedUri && r.a.syntax[2], https:r=>!r.affectedUri && r.a.syntax[3],
    fragment:r=>!r.affectedUri && r.raw.includes("#") && !r.a.syntax[2] && !r.a.syntax[3],
    host:r=>!r.affectedHost && r.a.syntax[4], badHost:r=>!r.affectedHost && !r.a.syntax[4],
  },
},{
  implementation:"Python ipaddress and Node net.isIP",
  predicates:{
    v4:r=>r.packed?.length===4, v6:r=>r.packed?.length===16,
    mixed:r=>r.packed?.length===16 && r.host.includes("."),
    future:r=>!r.packed && r.host.startsWith("[v"),
  },
},{
  implementation:"Node URL, common relative references",
  predicates:{
    relative:r=>r.url && r.ref.startsWith("../"), client:r=>r.url && r.ref.includes("#"),
    emptyQuery:r=>r.url && r.ref==="?",
  },
},{
  model:"URI components and comparison keys, host sources, transport and verifier evidence (JavaScript)",
  predicates:{
    small:r=>!r.a.capacity, capable:r=>r.a.capacity,
    noHost:r=>r.a.checks && !r.a.checks[0], user:r=>r.a.checks?.[0] && !r.a.checks[1],
    plain:r=>r.a.checks?.[1], httpPort:r=>r.a.origin?.[2]==="80", tlsPort:r=>r.a.origin?.[2]==="443",
    large:r=>r.addr?.host && r.addr.port>2n**64n, zeros:r=>r.a.origin && r.raw.includes(":00080"),
    options:r=>r.a.normal && r.method==="OPTIONS" && !r.addr.path,
    slash:r=>r.a.normal && r.method!=="OPTIONS" && !r.addr.path,
    unescape:r=>r.a.normal && r.raw.includes("%7e"), escaped:r=>r.a.normal && r.raw.includes("%2f"),
    equivalent:r=>r.a.same?.[2] && !r.a.same[0], conflict:r=>r.a.distinct===false,
    separate:r=>r.a.same?.[2]===false,
    invalid:r=>!r.a.target, absolute:r=>r.ref.startsWith("other:"),
    star:r=>r.a.usage[2], tunnel:r=>r.a.usage[3], wrong:r=>r.a.tunnel && !r.a.usage[3],
    regular:r=>r.a.usage[4], missing:r=>!r.a.usage[0] && !r.pseudo && !r.headers.length,
    pseudo:r=>r.a.usage[0] && !r.supplied, first:r=>r.a.usage[1] && r.supplied,
    late:r=>!r.a.usage[1], duplicate:r=>!r.a.usage[0] && r.headers[1]?.[0]==="hOST" && r.headers[0][0]==="hOST",
    regName:r=>r.affectedHost && r.a.syntax[4], numericName:r=>r.affectedUri && !!r.addr,
    dns:r=>typeof r.a.service.id==="string", exact:r=>r.packed && r.a.service.verify[0],
    differs:r=>r.packed && !r.bits[0] && r.bits[7], untrusted:r=>!r.bits[7],
    special:r=>!r.a.service.verify[0] && r.a.service.verify[1],
    confirm:r=>r.bits[2] && !r.policy, log:r=>!r.bits[2] && r.bits[5] && !r.policy,
    disable:r=>!r.bits[2] && !r.bits[5], terminate:r=>r.policy && !r.a.service.verify[3],
    secured:r=>r.secure, exposed:r=>!r.admissible, leak:r=>!r.a.service.origin[2],
    tcp:r=>r.direct, indirect:r=>r.direct && !r.packed, mismatch:r=>!!r.a.service.id && !r.bits[0],
    secureOne:r=>!r.bits[8] && r.major===1 && r.auth,
    multiplex:r=>!r.bits[8] && r.major>1 && r.auth, assertion:r=>!r.bits[8] && r.major>1 && !r.bits[16] && r.bits[17],
    delegated:r=>!r.auth && r.a.service.origin[6], interim:r=>r.code===101,
    wrongTarget:r=>!r.bits[18] && r.auth, shared:r=>!r.a.service.origin[7],
    gateway:r=>r.bits[24] && !r.admissible, reject:r=>!r.a.service.origin[8],
  },
});
