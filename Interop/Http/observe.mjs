import { observations } from "../observations.mjs";

// A quoted value ending in a literal backslash before another parameter
// makes Message.get_content_charset() an unreliable oracle downstream.
export const terminalBackslash = raw => /(?:^|[^\\])(?:\\\\)+"[\t ]*;/.test(raw);

// Only generated inputs reach this function, after every peer comparison on
// the batch has succeeded. Predicates check the structural branch exercised
// by the input and verified result rather than counting generator tags alone.
export function record(results) {
  const kind = (...kinds) => ({row}) => kinds.includes(row.kind);
  const lexical = kind("lex", "comment", "quote", "quoted");
  const fields = ({row, ours}) => row.kind === "fields" && ours !== null;
  const dates = kind("date", "timeError", "pivot", "dateSyntax");
  const types = kind("media", "mediaSyntax", "duplicate", "slots", "escaped", "extension",
    "beforeEquals", "afterEquals");
  const named = (row, name) => row.fields.filter(([k]) => k.toLowerCase() === name);
  const peer = (peers, implementation, predicates) => ({peers, implementation, predicates});
  observations("Http", results,
    peer(["python-abnf"], "abnf RFC 9110 Rule.parse_all and named parse-tree nodes", {
      emptyValue: r => lexical(r) && r.row.raw === "" && r.ours["field-value"],
      fieldValue: r => lexical(r) && r.ours["field-value"] &&
        /[\t ]/.test(r.row.raw) && /[\x80-\xff]/.test(r.row.raw),
      invalidFieldValue: r => lexical(r) && !r.ours["field-value"],
      emptyOws: r => lexical(r) && r.ours.OWS && r.ours.BWS && !r.ours.RWS,
      rws: r => lexical(r) && r.ours.OWS && r.ours.BWS && r.ours.RWS,
      nonWhitespace: r => lexical(r) && !r.ours.OWS && !r.ours.RWS && !r.ours.BWS,
      quotedSyntax: r => kind("quote", "quoted")(r) && Array.isArray(r.ours.fragments) &&
        r.ours.fragments.some(f => f.length === 1) && r.ours.fragments.some(f => f.length === 2),
      invalidQuoted: r => kind("quote", "quoted")(r) && !r.ours["quoted-string"],
      commentSyntax: r => r.row.kind === "comment" && Array.isArray(r.ours.events) &&
        r.ours.events.includes("(") && r.ours.events.some(e => e.startsWith("\\")),
      invalidComment: r => r.row.kind === "comment" && !r.ours.comment,
      emptySenderList: r => r.row.kind === "list" && Array.isArray(r.ours) && r.ours.length === 0,
      senderList: r => r.row.kind === "list" && Array.isArray(r.ours) && r.ours.length > 0,
      invalidSenderList: r => r.row.kind === "list" && r.ours === null,
      parameters: r => r.row.kind === "parameters" && Array.isArray(r.ours) && r.ours.length > 0,
      emptyParameterSlots: r => r.row.kind === "parameters" && Array.isArray(r.ours) &&
        /;[ \t]*;/.test(r.row.raw),
      invalidParameters: r => r.row.kind === "parameters" && r.ours === null,
      beforeEquals: r => r.row.kind === "beforeEquals" && r.ours === null,
      afterEquals: r => r.row.kind === "afterEquals" && r.ours === null,
      typeSyntax: r => types(r) && r.ours !== null && Array.isArray(r.ours.entries),
      invalidMediaType: r => types(r) && r.ours === null,
      duplicateSyntax: r => r.row.kind === "duplicate" && r.ours !== null &&
        r.ours.unique === false && r.ours.entries.length >= 2,
      dateSyntax: r => dates(r) && r.ours.syntax === true,
      invalidDateSyntax: r => dates(r) && r.ours.syntax === false,
    }),
    peer(["node-builtins", "python-abnf"], "Node validateHeaderName and abnf field-name/token", {
      token: r => lexical(r) && r.ours.token === true,
      invalidToken: r => lexical(r) && r.ours.token === false,
    }),
    peer(["node-builtins"], "Node http, llhttp and util.MIMEType", {
      valueAlphabet: r => lexical(r) && r.ours.afterTrim === true &&
        !r.ours["field-value"] && r.row.raw.length > 0,
      invalidValueAlphabet: r => lexical(r) && r.ours.afterTrim === false,
      once: r => fields(r) && r.row.keys.some((k, i) =>
        k.startsWith("x-") && r.ours.distinct[i].length === 1),
      combination: r => fields(r) && r.row.keys.some((k, i) =>
        k.startsWith("x-") && r.ours.distinct[i].length > 1 && r.ours.joined[i]?.includes(", ")),
      cookies: r => fields(r) && named(r.row, "set-cookie").length > 1 &&
        named(r.row, "set-cookie").some(([,v]) => v.includes(", ")),
      unquote: r => r.row.kind === "quoted" && typeof r.ours.decoded === "string" &&
        /\\["\\]/.test(r.row.raw),
      optionalEscape: r => r.row.kind === "escaped" && r.ours !== null &&
        /\\[A-Za-z]/.test(r.row.raw) && !r.ours.params[0][1].includes("\\"),
      emptySlots: r => r.row.kind === "slots" && r.ours !== null &&
        /;[ \t]*;/.test(r.row.raw) && r.ours.params.length === 1,
      tokenPair: r => r.row.kind === "tokenPair" && Array.isArray(r.ours) &&
        typeof r.ours[0] === "string" && r.ours[0] === r.ours[1],
      quoteStyle: r => r.row.kind === "quoteStyle" && typeof r.ours === "string" &&
        /\\[A-Za-z]/.test(r.row.raw) && !/\\[A-Za-z]/.test(r.ours),
      preferred: r => r.row.kind === "preferred" && r.ours === "text/html;charset=utf-8" &&
        r.row.raw !== r.ours,
    }),
    peer(["guava"], "Guava MediaType.parse and equals under the standard comparison profile", {
      typePair: r => r.row.kind === "typePair" && r.ours === true,
      typeMismatch: r => r.row.kind === "typePair" && r.ours === false,
      multiplicity: r => r.row.kind === "countPair" && r.ours === true,
      multiplicityMismatch: r => r.row.kind === "countPair" && r.ours === false,
      boundaryCase: r => r.row.kind === "boundaryPair" && r.ours === true,
      boundaryMismatch: r => r.row.kind === "boundaryPair" && r.ours === false,
    }),
    peer(["h11", "node-builtins"], "h11 Response.headers.raw_items and Node rawHeaders", {
      order: r => fields(r) && r.row.fields.some(([k]) => /[A-Z]/.test(k) && /[a-z]/.test(k)),
      trimmedLine: r => fields(r) && r.row.fields.some(([,v], i) =>
        (/^[ \t]/.test(v) || /[ \t]$/.test(v)) && r.ours.ordered[i][1].includes("\t ")),
    }),
    peer(["h11"], "h11 get_comma_header for Connection", {
      options: r => fields(r) && (r.ours.options?.length ?? 0) > 0,
      vacancies: r => fields(r) && named(r.row, "connection").some(([,v]) =>
        v.includes(",") && /(^|,)[ \t]*(,|$)/.test(v)),
    }),
    peer(["python-stdlib"], "CPython urllib.request.parse_http_list on quoted items", {
      quotedList: r => r.row.kind === "quotedList" && Array.isArray(r.ours) &&
        r.ours.some(s => s.includes(",")),
    }),
    peer(["go-stdlib", "node-builtins"], "Go textproto and Node headersDistinct, Go mime and Node MIMEType", {
      selected: r => fields(r) && r.ours.distinct.some(xs => xs.length === 0) &&
        r.ours.distinct.some(xs => xs.includes("")) && r.ours.distinct.some(xs => xs.length > 1),
      media: r => r.row.kind === "media" && r.ours !== null &&
        /[A-Z]/.test(r.row.raw.split(";")[0]) &&
        r.ours.params.some(([k]) => !r.row.raw.includes(k + "=")),
    }),
    peer(["go-stdlib"], "Go httputil.ReverseProxy, http.ParseTime and Time.Format", {
      proxy: r => fields(r) && r.row.keys.some((k, i) =>
        k.startsWith("x-") && r.ours.relayed[i].length > 1) &&
        r.ours.relayed[r.row.keys.indexOf("x-empty")]?.includes(""),
      connection: r => fields(r) && r.row.keys.some((k, i) =>
        k !== "connection" && r.ours.distinct[i].length > 0 && r.ours.relayed[i].length === 0),
      imfDate: r => r.row.kind === "date" && Array.isArray(r.ours.utc) &&
        /^[A-Z][a-z]{2}, \d{2} /.test(r.row.raw),
      rfc850Date: r => r.row.kind === "date" && Array.isArray(r.ours.utc) &&
        /^[A-Z][a-z]+day, \d{2}-/.test(r.row.raw),
      asctimeDate: r => r.row.kind === "date" && Array.isArray(r.ours.utc) &&
        !r.row.raw.endsWith("GMT") && /  \d /.test(r.row.raw),
      invalidDate: r => r.row.kind === "timeError" && r.ours.syntax === true && r.ours.utc === null,
      imf: r => r.row.kind === "date" && typeof r.ours.output === "string" &&
        r.ours.output.length === 29 && !r.row.raw.endsWith("GMT"),
    }),
    peer(["python-stdlib"], "CPython email.message.Message.get_content_charset", {
      charset: r => r.row.kind === "media" && /charset=/i.test(r.row.raw) &&
        !terminalBackslash(r.row.raw) &&
        /[A-Z]/.test(r.row.raw.match(/charset=("?[^";]+"?)/i)?.[1] ?? "") &&
        typeof r.ours?.charset === "string",
    }),
    peer(["python-stdlib"], "CPython EmailMessage.items and get_content_type on parsed parts", {
      unfolded: r => r.row.kind === "partFields" && Array.isArray(r.ours) &&
        /\r\n[ \t]+\S/.test(r.row.body),
      textDefault: r => r.row.kind === "partFields" && Array.isArray(r.ours) &&
        r.ours.some(p => p.default === "text/plain"),
      digestDefault: r => r.row.kind === "partFields" && Array.isArray(r.ours) &&
        r.ours.some(p => p.default === "message/rfc822"),
    }),
    peer(["go-stdlib"], "Go multipart.Writer.SetBoundary, CreatePart and Close", {
      initialSpaceBoundary: r => r.row.kind === "boundary" && r.ours === true &&
        r.row.raw.startsWith(" "),
      internalSpaceBoundary: r => r.row.kind === "boundary" && r.ours === true &&
        /^[^ ].* [^ ]$/.test(r.row.raw),
      trailingSpaceBoundary: r => r.row.kind === "boundary" && r.ours === false &&
        r.row.raw.endsWith(" "),
      invalidBoundary: r => r.row.kind === "boundary" && r.ours === false &&
        (r.row.raw.length === 0 || r.row.raw.length > 70),
      writes: r => r.row.kind === "compose" && typeof r.ours === "string" &&
        r.ours.includes("\r\n") && r.row.parts.some(p => /[\x00\r\n\x80-\xff]/.test(p)),
    }),
    peer(["go-stdlib", "python-stdlib"], "Go mime/multipart and CPython email.parser.BytesParser", {
      multipart: r => r.row.kind === "multipart" && r.ours !== null &&
        !r.row.body.startsWith("--" + r.ours.boundary) && !r.row.body.endsWith("--"),
      transportPadding: r => r.row.kind === "padded" && r.ours !== null &&
        r.ours.payloads.length > 0,
    }),
  );
}
