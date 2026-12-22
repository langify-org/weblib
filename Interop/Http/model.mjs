// Independent, single-pass recognizers. A string has one code unit per octet.
import { isDeepStrictEqual as equal } from "node:util";

export const lower = s => s.replace(/[A-Z]/g, c => c.toLowerCase());
const trim = s => s.replace(/^[\t ]+|[\t ]+$/g, "");
const visible = /[^\t -~\x80-\xff]/;
const whitespace = s => !/[^ \t]/.test(s);
const token = /^[!#$%&'*+.^_\x60|~a-zA-Z0-9-]+$/;
const valid = s => !visible.test(s) && trim(s) === s;
const str = /"(?:[\t !#-\[\]-~\x80-\xff]|\\[\t -~\x80-\xff])*"/y;

function scan(s) {
  let pos = 0;
  const word = new RegExp(token.source.slice(1, -1), "y");
  function match(re) {
    re.lastIndex = pos;
    const value = re.exec(s);
    if (!value) return null;
    pos = re.lastIndex;
    return value[0];
  }
  return {
    end: () => pos === s.length,
    literal: c => s[pos] === c && ++pos > 0,
    word: () => match(word),
    space: () => match(/[ \t]*/y),
    value() {
      const plain = match(word);
      if (plain !== null) return [plain,false];
      const quoted = match(str);
      if (quoted === null) return null;
      return [quoted.slice(1,-1).replace(/\\(.)/g, "$1"),true];
    },
  };
}

function params(scanner) {
  const entries = [];
  while (!scanner.end()) {
    scanner.space();
    if (!scanner.literal(";")) return [];
    scanner.space();
    const name = scanner.word();
    if (!name) {
      entries.push(null);
      continue;
    }
    if (!scanner.literal("=")) return [];
    const v = scanner.value();
    if (!v) return [];
    entries.push([name,v]);
  }
  return [entries];
}

function media(s) {
  const input = scan(s);
  const type = input.word();
  if (!type || !input.literal("/")) return [];
  const subtype = input.word();
  return subtype ? params(input).map(ps => [type,[subtype,ps]]) : [];
}

function comment(s) {
  let level = 0;
  let preferred = true;
  if (!s || visible.test(s)) return [];
  for (let i = 0; i < s.length; i++) {
    if (s[i] === "(") level++;
    else if (!level) return [];
    else if (s[i] === ")") level--;
    else if (s[i] === "\\") {
      if (++i === s.length) return [];
      if (!"()\\".includes(s[i])) preferred = false;
    }
    if (level === 0 && i !== s.length - 1) return [];
  }
  return level === 0 ? [preferred] : [];
}

function list({csv,low,high,bits},budget) {
  const input = scan(csv);
  const elements = [];
  let empty = 0;
  if (csv) {
    for (;;) {
      const el = input.value();
      if (el) elements.push(el[0]);
      else empty++;
      if (input.end()) break;
      input.space();
      if (!input.literal(",")) return [];
      input.space();
    }
  }
  if (empty > budget || elements.length < low || (bits[19] && elements.length > high)) return [];
  return [elements];
}

function grouped(fs) {
  const groups = new Map();
  for (const [name,value] of fs) {
    const k = lower(name);
    if (!groups.has(k)) groups.set(k,[]);
    groups.get(k).push(value);
  }
  return groups;
}

function fieldResult({name,key,headers,trailers,output,ws,bits:b}) {
  const k = lower(key);
  const from = grouped(headers);
  const to = grouped(output);
  const values = from.get(k) ?? [];
  const known = n => n === "date" || (n === "host" && b[3]) || (n === "connection" && b[4]);
  const required = n => n !== k || !b.slice(0,3).includes(true);
  const multiple = n => ["set-cookie","accept","x-list"].includes(n);
  const all = [...headers,...trailers];
  const merged = grouped(all);
  function view(join,space) {
    if (!values.length) return ["absent"];
    if (values.length === 1) return ["combined",...values];
    if (!multiple(k)) return ["duplicate",...values];
    if (!join || k === "set-cookie") return ["separate",...values];
    return whitespace(space) ? ["combined",values.join("," + space)] : null;
  }
  const priority = headers.map(([n]) => ["host","date"].includes(lower(n)));
  return {
    sameName: lower(key) === (b[12] ? lower(name) : k), values,
    meaning: [1,2].map(v => values.length ? "1"+k+values.join(",") : "1."+v+k),
    ignorable: !b[5] || !merged.has(k),
    view: view(b[6],ws), joined: view(true," "), sameOrder: equal(from,to),
    sender: all.every(([n,v]) => token.test(n) && valid(v)) &&
      [...merged].every(([n,vs]) => vs.length <= 1 || multiple(n)),
    pass: headers.filter(([n]) => required(lower(n))),
    forwards: [...from].every(([n,vs]) => !required(n) || equal(vs,to.get(n))),
    header: headers.filter(([n]) => known(lower(n))),
    trailer: trailers.filter(([n]) => known(lower(n))),
    core: b[3] && b[4],
    priority: priority.indexOf(false) === -1 || priority.lastIndexOf(true) < priority.indexOf(false),
    apply: b[7] && b[8],
  };
}

function limits({key,headers,raw,limit,total,action,take,status,bits:b}) {
  const fits = total <= 4*limit && headers.every(([k,v]) => k.length+1+v.length <= limit)
    && (grouped(headers).get(lower(key)) ?? []).join(",").length <= limit*2;
  let client = null;
  if (raw.length <= limit) client = [raw];
  else if (b[9] && b[10]) {
    if (action === 1) client = [];
    if (action === 2 && take <= limit) client = [raw.slice(0,take)];
  }
  const s = b[11] ? raw.replace(/[\0\r\n]/g," ") : raw;
  return {
    fits, server: fits ? status === null : status >= 400 && status < 500,
    client, trim: trim(raw),
    clean: /[\0\r\n]/.test(s) || (!b[12] && visible.test(s)) ? null : trim(s),
    ascii: valid(raw) && !/[\x80-\xff]/.test(raw),
  };
}

function meaning({key,headers,charset,breaks,boundary,bits:b},ms,ns) {
  const normal = ([t,[s,ps]]) => {
    const entries = [];
    for (const [name,[v]] of ps.filter(Boolean)) {
      const n = lower(name);
      if (n === "x" && !b[13]) continue;
      entries.push([n,n === "charset" || (n === "k" && b[14]) ? lower(v) : v]);
    }
    return [lower(t),[lower(s),entries]];
  };
  function equivalent(x,y) {
    const [t,[s,p]] = normal(x);
    const [u,[r,q]] = normal(y);
    return t === u && s === r && equal(grouped(p),grouped(q));
  }
  const types = grouped(headers).get("content-type") ?? [];
  const parsed = types.length === 1 ? media(types[0]) : [];
  return {
    key: ms.map(normal), equivalent: ms.flatMap(x => ns.map(y => equivalent(x,y))),
    charset: token.test(charset),
    charsets: ms.map(([, [,ps]]) => ps.filter(Boolean).every(([n,[v]]) =>
      lower(n) !== "charset" || ["utf-8","us-ascii"].includes(lower(v)))),
    registry: ms.map(([t,[s,ps]]) => ["host","content-type","set-cookie","accept"].includes(lower(key)) &&
      ["text/plain","text/html","text/event-stream","application/json","multipart/form-data"].includes(lower(t+"/"+s))
      && ps.filter(Boolean).every(([n,[v]]) => lower(n) !== "charset" || ["utf-8","us-ascii"].includes(lower(v)))),
    multipart: ms.map(([t,[,ps]]) => lower(t) === "multipart" && !!boundary &&
      ps.filter(Boolean).some(([n,[v]]) => lower(n) === "boundary" && v === boundary)
      && breaks.every(x => x === "\r\n")),
    target: b[15] ? b[16] ? "enclosed" : "selected" : null,
    sends: !b[17] || !ns.length || parsed.some(m => equivalent(m,ns[0])),
    permitted: types.length ? parsed : ["default","examine"],
    resolved: types.length ? parsed : [b[18] ? ms[0] ?? null : ["application",["octet-stream",[]]]],
    chosen: types.length ? parsed : [b[18] ? "examine" : "default"],
  };
}

export function expected(r) {
  const {name,raw,ws,quoted,bits:b} = r;
  const read = scan(quoted);
  const q = read.value();
  const unquote = q?.[1] && read.end() ? [q[0]] : [];
  const escape = unquote.map(() => !/\\[^"\\]/.test(quoted.replace(/\\\\/g,"")));
  const cm = comment(r.comment);
  const parameters = params(scan(r.suffix));
  const ms = media(r.media);
  const ns = media(r.other);
  const w = whitespace(ws);
  const rules = [w,w && !!ws,w];
  const preferred = [b[19] ? ws === " " : !ws || b[20], ws === " ", !ws];
  return {
    syntax: [token.test(name),valid(raw),...rules,!!unquote.length,!!cm.length,!!parameters.length,!!ms.length,!!ns.length],
    space: rules.map((ok,i) => [ok && (i !== 2 || !ws),[ok && preferred[i],ok ? i === 2 ? "" : " " : null]]),
    unquote, escape, comment: cm, allowed: b[20] ? cm : [],
    parameters, lists: [list(r,0),list(r,r.budget)], media: ms, other: ns,
    fields: fieldResult(r), limits: limits(r), meaning: meaning(r,ms,ns),
  };
}
