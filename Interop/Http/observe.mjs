import { observations } from "../observations.mjs";

// A quoted value ending in a literal backslash before another parameter
// makes Message.get_content_charset() an unreliable oracle downstream.
export const terminalBackslash = raw => /(?:^|[^\\])(?:\\\\)+"[\t ]*;/.test(raw);

// Only generated inputs reach this function. Conditions describe the inputs,
// never an inference about a peer's unobserved internals.
export function record(rows) {
  const kind = (...kinds) => row => kinds.includes(row.kind);
  const lexical = kind("lex", "comment", "quote", "quoted");
  const fields = kind("fields");
  const dates = kind("date", "timeError", "pivot", "dateSyntax");
  const envelope = kind("multipart", "padded");
  const types = kind("media", "mediaSyntax", "duplicate", "slots", "escaped", "extension",
    "beforeEquals", "afterEquals");
  const named = (row, name) => row.fields.filter(([k]) => k.toLowerCase() === name);
  const repeated = row => row.keys.some(k => k.startsWith("x-") && named(row, k.toLowerCase()).length > 1);
  const peer = (peers, implementation, predicates) => ({peers, implementation, predicates});
  observations("Http", rows,
    peer(["python-abnf"], "abnf RFC 9110 Rule.parse_all and named parse-tree nodes", {
      fieldValue: lexical,
      whitespace: lexical,
      quotedSyntax: kind("quote", "quoted"),
      commentSyntax: kind("comment"),
      senderList: kind("list"),
      parameters: kind("parameters"),
      typeSyntax: types,
      duplicateSyntax: kind("duplicate"),
      equals: kind("beforeEquals", "afterEquals"),
      dateSyntax: dates,
    }),
    peer(["node-builtins", "python-abnf"], "Node validateHeaderName and abnf field-name/token", {
      token: lexical,
    }),
    peer(["node-builtins"], "Node http, llhttp and util.MIMEType", {
      valueAlphabet: lexical,
      once: row => fields(row) && row.keys.some(k =>
        k.startsWith("x-") && named(row, k.toLowerCase()).length === 1),
      combination: row => fields(row) && repeated(row),
      cookies: row => fields(row) && named(row, "set-cookie").length > 1,
      unquote: kind("quoted"),
      optionalEscape: kind("escaped"),
      emptySlots: kind("slots"),
      tokenPair: kind("tokenPair"),
      quoteStyle: kind("quoteStyle"),
      preferred: kind("preferred"),
    }),
    peer(["guava"], "Guava MediaType.parse and equals under the standard comparison profile", {
      typePair: kind("typePair"),
      multiplicity: kind("countPair"),
      boundaryCase: kind("boundaryPair"),
    }),
    peer(["h11", "node-builtins"], "h11 Response.headers.raw_items and Node rawHeaders", {
      order: fields,
    }),
    peer(["h11"], "h11 get_comma_header for Connection", {
      options: row => fields(row) && named(row, "connection").length > 0,
      vacancies: row => fields(row) && named(row, "connection").some(([,v]) =>
        v.includes(",") && /(^|,)[ \t]*(,|$)/.test(v)),
    }),
    peer(["python-stdlib"], "CPython urllib.request.parse_http_list on quoted items", {
      quotedList: kind("quotedList"),
    }),
    peer(["go-stdlib", "node-builtins"], "Go textproto and Node headersDistinct, Go mime and Node MIMEType", {
      selected: fields,
      media: kind("media"),
    }),
    peer(["go-stdlib"], "Go httputil.ReverseProxy, http.ParseTime and Time.Format", {
      proxy: fields,
      connection: row => fields(row) && named(row, "connection").length > 0,
      date: kind("date", "timeError"),
      imf: kind("date"),
    }),
    peer(["python-stdlib"], "CPython email.message.Message.get_content_charset", {
      charset: row => row.kind === "media" && /charset=/i.test(row.raw) && !terminalBackslash(row.raw),
    }),
    peer(["python-stdlib"], "CPython EmailMessage.items and get_content_type on parsed parts", {
      unfolded: kind("partFields"),
      partDefault: kind("partFields"),
    }),
    peer(["go-stdlib"], "Go multipart.Writer.SetBoundary, CreatePart and Close", {
      boundary: kind("boundary"),
      writes: kind("compose"),
    }),
    peer(["go-stdlib", "python-stdlib"], "Go mime/multipart and CPython email.parser.BytesParser", {
      multipart: envelope,
      transportPadding: kind("padded"),
    }),
  );
}
