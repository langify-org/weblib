# Running and interpreting external comparisons

[Weblib](../README.md) · [日本語](README.ja.md) · [Interop policy](../policy/interop.md) · [What to prove](../docs/principles.md)

These comparisons run Weblib executables against other implementations, models and published examples. To reproduce the [case counts](../docs/progress/comparisons.md), run the following at the repository root on Linux. Nix pins the tools and test data.

```sh
nix run .#coverage > coverage.md
```

The default `nix develop` shell adds no comparison runtimes. Use `nix develop .#interop -c lake test -- interop` for all suites or `nix develop .#uri -c lake test -- Uri` for one. Shell names are lowercase directory names. For full runs, [Nix](default.nix) sets `WEBLIB_PEERS` to a directory of runners. Each runner supplies its own `PATH` and fixtures to `check.sh`.

The [coverage rules](../policy/coverage.md) also count which conditions the generated inputs reached. The report below lists results by comparison and counts passed, skipped and failed suites. Build logs and a breakdown of unsupported features go to stderr.

| Name | What is observed | External dependencies |
| --- | --- | --- |
| [Abnf](Abnf/compare.mjs) | Source acceptance and word membership under generated grammars | [Python abnf 2.5.1](https://pypi.org/project/abnf/2.5.1/) |
| [Http](Http/compare.mjs) | [Fields, forwarding, dates, Content-Type and multipart](#http) | Node.js, Go, CPython, h11, Python abnf, Guava |
| [Greeting](Greeting/batch.mjs) | IDs, greeting, argument errors and silence on notification | Node.js |
| [JsonPointer](JsonPointer/keys.mjs) | Keys from the ABNF decoder and an independent model, distinguishing the empty path from rejection | Node.js and optional [C++](JsonPointer/keys.cpp) |
| [JsonRpc](JsonRpc/store.mjs) | The [sequential store](../examples/JsonRpc/Store.lean) and a state transition model, including updates by notifications | Node.js |
| [JsonSchema](JsonSchema/suite.mjs) | Document evaluation and the CLI on the same upstream cases, plus separate format assertions | Node.js regex search and a [pinned archive](JsonSchema/upstream.json) |
| [JsonText](JsonText/Suite.lean) | Byte acceptance and rejection, recording discretionary cases separately | [JSONTestSuite](https://github.com/nst/JSONTestSuite) |
| [Uri](Uri/compare.mjs) | Syntax, component boundaries, resolution, comparison and application decisions | [uriparser 1.0.3](https://uriparser.github.io/), Python abnf 2.5.1 and the Python standard library |
| [Sse](Sse/compare.mjs) | Wire grammar, decoding, per-chunk callbacks and committed ID, final state | [eventsource-parser 4.1.3](https://www.npmjs.com/package/eventsource-parser/v/4.1.3), Node.js, Python abnf 2.5.1 |

## Replaying differential property tests

[Lean generates inputs](WeblibInterop.lean). Each suite handles shrinking. Node.js sends them to the executable and compares the results.

- [Abnf](Abnf/Generate.lean) sends each of 640 rulelists to both Lean editions without newline repair. The [Python adapter](Abnf/peer.py) checks RFC 5234 syntax with `rfc5234.Rule` and the update with `ABNFGrammarRule`. Only the update accepts `%i` and `%s`. For accepted closed grammars both runs use the same Python visitor to test words. Prose, recursion, malformed rules and comments around `=` exercise syntax only. The visitor treats some such comments as extensions.
- [JsonPointer](JsonPointer/Generate.lean) generates 128 strings. The comparison distinguishes decoded key sequences, the empty path for the root and invalid syntax. Nix adds [nlohmann/json](JsonPointer/keys.cpp) as a peer. This comparison stops before looking up a document location.
- [JsonRpc](JsonRpc/Generate.lean) generates 48 batches of 1–24 elements each. Later `get` replies expose state changes. The model expects the sequential server’s reply order. The [protocol](../Spec/JsonRpc/Batch/Defs.lean) allows permutations.
- [Sse](Sse/Generate.lean) generates 1,024 byte streams and chunk boundaries. [Python](Sse/wire.py) checks strict UTF-8 and the producer grammar. Node’s `TextDecoder` and `MIMEType` check decoding and MIME essence. Compare eventsource-parser callbacks and committed IDs after each chunk, including splits inside BOM and CRLF. Check the numeric retry callback and recover the exact decimal value with `BigInt`. The model takes the origin and closed flag as inputs. It runs without a browser.
- [Uri](Uri/Generate.lean) generates 1,440 cases. [Node.js](Uri/compare.mjs) launches the C++ and Python peers separately and compares normalization directly with C++. Models that consume components receive them alongside the original input. [uriparser](Uri/peer.cpp) provides component ranges, resolution and normalization with original port spelling. [Python](Uri/peer.py) checks the grammar with abnf and uses standard codecs, address utilities and URL operations. The profile model covers the supplied registry, defaults, alias evidence, media and access rules. The IDNA fixture has one internationalized label. No live DNS or network requests.

Each suite starts at seed `20261221` by default. For a mismatch that reproduces in isolation, the runner removes characters or requests while the failure persists. Replay the reported seed on the same commit.

```sh
nix develop .#abnf -c env WEBLIB_SEED=42 lake test -- Abnf
nix develop .#http -c env WEBLIB_SEED=42 lake test -- Http
nix develop .#jsonpointer -c env WEBLIB_SEED=42 lake test -- JsonPointer
nix develop .#jsonrpc -c env WEBLIB_SEED=42 lake test -- JsonRpc
nix develop .#uri -c env WEBLIB_SEED=42 lake test -- Uri
nix develop .#sse -c env WEBLIB_SEED=42 lake test -- Sse
```

### A difference in the ABNF peer

For `x = <a date>` followed by CRLF, Python abnf 2.5.1’s `rfc5234.Rule` rejects the rulelist. Its `element` omits `prose-val`, which [RFC 5234 §4](https://www.rfc-editor.org/rfc/rfc5234.html#section-4) allows. For unprefixed prose we therefore compare both modes with the common production in `ABNFGrammarRule`. The [fixed example](../examples/Abnf.lean) checks both Lean editions separately. The two Python entry points belong to one library.

### URI comparison boundaries

For `/.//g` against `x:/a`, uriparser adds `/.` to preserve an authority-free path starting with `//` during serialization. [The adapter](Uri/peer.py) checks that spelling before comparing components. The C resolver drops the leading slash for `x:a/../b` and compares the spelling of `X:g` and an `x` base literally. We use a [Python model](../docs/progress/comparisons.md#obs-Uri.rootless) for rootless cancellation and case-insensitive scheme reuse.

### SSE comparison boundaries

`lake exe progress verify` checks the [grammar fixture](Sse/stream.abnf) against the HTML snapshot. The [runner](Sse/SseSuite.lean) restores CRLF and compiles it under both ABNF editions. It requires a single matching grammar and compares its acceptance with `validWire` on every generated input. This cross-check shares Weblib’s ABNF machinery. The independent producer check uses [Python](Sse/wire.py).

The [JavaScript model](Sse/compare.mjs) supplies the final URL’s origin and the closed state. It pairs each numeric retry callback with an exact `BigInt` parsed from the line. The callback alone cannot distinguish `9007199254740993` from its rounded value. [Fixed regression cases](../examples/Sse.lean) run with the Lean examples and earn no generated hits.

### HTTP

[Lean](Http/Generate.lean) generates the entire batch before any adapter runs. Code points 0–255 carry individual octets through JSONL. [Node](Http/compare.mjs) checks the [Lean executable](Http/HttpSuite.lean), the external peers and the [fixed discrepancies](Http/regressions.mjs). The [observation keys](Http/observe.mjs) refer only to generated comparisons. A checked row can include an expected difference. Neither a fixed regression nor a check for a known difference earns agreement credit.

- [Node.js 24.22.3](Http/node.mjs) uses llhttp 9.4.4 on an in-memory response. Compare original order and case, individual values, comma-SP for generated extension names, and separate Set-Cookie entries via [three header views](https://nodejs.org/api/http.html#messageheadersdistinct). The name and value validators check alphabets. `util.MIMEType` exposes essence, parameters and serialization. Test quoted tokens, escaped letters and quoting required by separators. For the compact HTML example keep `utf-8` lowercase because the [WHATWG serializer](https://mimesniff.spec.whatwg.org/#serialize-a-mime-type) preserves value case.
- [Go 1.27.4](Http/peer.go) compares per-name values via `net/textproto` and `Header.Values`. Capture the request passed to the transport by an actual [ReverseProxy](https://pkg.go.dev/net/http/httputil#ReverseProxy). Compare removal of nominated fields and retention of the generated subset. [MIME parsing](https://pkg.go.dev/mime#ParseMediaType) exposes a map, so compare it only on unique names for agreement. `http.ParseTime` and `Time.Format` check UTC and IMF output on the shared range. [Multipart](https://pkg.go.dev/mime/multipart) checks boundary acceptance (each octet at the start, inside and at the end, lengths 0–71), writer bytes with zero to three occurrences of one part header and an empty epilogue, and raw part payloads.
- [Python adapter](Http/peer.py) uses [abnf 2.5.1](https://pypi.org/project/abnf/2.5.1/) for RFC 9110 syntax and tree fragments including sender Connection lists, comments, parameter occurrences and HTTP dates. [h11 0.16.0](https://github.com/python-hyper/h11/blob/v0.16.0/h11/_headers.py) exposes raw items and reads Connection tokens including vacant slots. CPython 3.14.10 `urllib.request.parse_http_list` checks quoted lists. [Email](https://docs.python.org/3/library/email.message.html) exposes charset, boundary, payloads, unfolded extension fields and the digest versus ordinary default.
- [Guava 33.4.8-jre](Http/Guava.java) parses two original ASCII spellings and compares them with [MediaType.equals](https://github.com/google/guava/blob/v33.4.8/guava/src/com/google/common/net/MediaType.java). Compare with `Media.equivalent .standard` on permutations, quoting and escaping, type, subtype, names, charset case, exact values including multipart boundaries, and missing or repeated parameters. Changing the multiplicity of a repeated attribute tests the comparison relation only. No duplicate recovery or registration check is inferred. The HTTP runner uses a single pinned JAR and the headless JDK. No Java build system or runtime is needed by the Lean libraries.
- [Nix pins](Http/peer.nix) use the [reviewed runtimes and licenses](../THIRD_PARTY_NOTICES.md). This set gives independent observations at the field, proxy, media and MIME layers without deploying a server. [httparse](https://docs.rs/httparse/latest/httparse/) and [curl's header API](https://curl.se/libcurl/c/curl_easy_header.html) would overlap mainly on line extraction. [Werkzeug](https://werkzeug.palletsprojects.com/en/stable/http/#werkzeug.http.parse_options_header) skips invalid options. No credit for general registration semantics, discretion over recovery, safety of truncation, complete MIME validity, arbitrary recipient limits or application decisions.

#### Differences on small inputs

The [inventory](../standards/inventory/rfc9110.json) links each peer and clause to a theorem in `Http.Witness`. The theorem checks Weblib's reading. The adapter checks the peer version above. An API for MIME, Fetch or lenient recovery may implement a different contract.

| Input | Weblib and observed peer behavior |
| --- | --- |
| `a/b;x=1;X=2` and `a/b;x=1;x=1` | Keep both occurrences ([§8.3.1](https://www.rfc-editor.org/rfc/rfc9110.html#section-8.3.1)), then flag duplicate names ([RFC 6838 §4.3](https://www.rfc-editor.org/rfc/rfc6838.html#section-4.3)). Node keeps the first. Go rejects the conflict and collapses the identical pair. |
| `a/b;x="\a"` and `a/b;;` | HTTP reads `a` and permits both empty slots ([§§5.6.4–6](https://www.rfc-editor.org/rfc/rfc9110.html#section-5.6.4)). Node agrees. Go retains `\a` and rejects the second input. |
| `a/b;x*=a` and `a/b;x*=utf-8''a` | The [§5.6.2 token](https://www.rfc-editor.org/rfc/rfc9110.html#section-5.6.2) includes `*`. HTTP and Node retain both names as `x*` and both values literally. Go applies [RFC 2231](https://www.rfc-editor.org/rfc/rfc2231.html) processing, dropping the former and producing `x=a` for the latter. |
| `a/b;x =y` and `a/b;x= y` | Both fail [§5.6.6](https://www.rfc-editor.org/rfc/rfc9110.html#section-5.6.6). Go returns `x=y` for both. Guava considers each equal to `a/b;x=y`. Node drops the former parameter and retains the leading space in the latter value. |
| `a/b;x="\\";charset=z` | A literal backslash precedes the closing quote. CPython `Message.get_content_charset()` misses `z` ([§8.3.2](https://www.rfc-editor.org/rfc/rfc9110.html#section-8.3.2)). `EmailMessage`, Go and Node retain it. Found by shrinking seed `20261221`. Continue checking all affected generated inputs against the modern header API without legacy credit. |
| Content-Type lines `a/b` and `a/c`, or `a/b;x="` and `"` | Repeated in both cases ([§8.3](https://www.rfc-editor.org/rfc/rfc9110.html#section-8.3)). Node `headers` keeps the first. `Response.blob().type` (Undici 7.30.2, [Fetch](https://fetch.spec.whatwg.org/#concept-header-extract-mime-type)) gives `a/c` and `a/b;x=", "`. See the [media witnesses](../Spec/Http/MediaWitnesses.lean). |
| `Tuesday, 01-Jan-69 00:00:00 GMT` | [§5.6.7](https://www.rfc-editor.org/rfc/rfc9110.html#section-5.6.7) with 2026-01-01 UTC and `upcoming` gives 2069. Go's fixed pivot gives 1969. |
| `Sun Jan  1 00:00:00 2000` and `Sat, 31 Dec 2016 23:59:60 GMT` | Both satisfy the grammar. Go accepts the wrong weekday and rejects the leap second. The [date witnesses](../Spec/Http/DateWitnesses.lean) require [weekday agreement](https://www.rfc-editor.org/rfc/rfc5322.html#section-3.3) and use a positive leap adjustment for that day. |
| `--a\n\n\n--a--` with boundary `a` | Go and CPython recover one empty part. [§8.3.3](https://www.rfc-editor.org/rfc/rfc9110.html#section-8.3.3) requires CRLF from senders. Both [strict envelope readings](../Spec/Http/Encapsulation.lean) reject LF alone. |

On a mismatch the runner deletes lines, parts and octets while preserving the failing comparison. Save the reduced JSON row as `case.jsonl` and run `WEBLIB_HTTP_REPLAY=$PWD/case.jsonl nix develop .#http -c lake test -- Http`. A replay emits no coverage observations.

## Counting published cases

[JSONTestSuite](https://github.com/nst/JSONTestSuite) specifies acceptance or rejection for 283 cases. It leaves 35 discretionary, so the runner records their outcomes separately.

[JSON Schema](JsonSchema/suite.mjs) sends the same 1,392 cases down two paths. A separate suite exercises the `format` checkers.

| Subject | Matched | Unsupported |
| --- | ---: | ---: |
| [Document evaluation](../docs/jsonschema/document.md) | 1,392 | 0 |
| [`validate`](../docs/jsonschema/implementation.md) | 920 | 472 |
| [`format`](../docs/standards/formats.md) | 234 | 576 |

The [format comparison](JsonSchema/Formats.lean) uses `false` for rejection and `null` for an unavailable checker. Adding a checker with its proof to [`provedFormats`](../Spec/JsonSchema/Formats.lean) includes its cases on the next run.

## Run without Nix

Use Lean 4.37.1 and Bash. All suites except JsonText use Node.js 24. Abnf, Http, Uri and Sse also use Python 3. JsonSchema uses GNU tar and gzip. Pass a name from the first table to select one suite.

```sh
lake test -- interop > coverage.md
lake test -- Greeting
WEBLIB_SEED=42 lake test -- JsonPointer
```

- `WEBLIB_ABNF_PEER` — Path to the abnf 2.5.1 wheel for Python 3. Abnf, Http, Uri and Sse skip when unset
- `WEBLIB_HTTP_GO` — Path to the Go adapter built with `go build -trimpath -o /tmp/weblib-http Interop/Http/peer.go`. Http skips when unset. Install h11 0.16.0 for Python as well
- `WEBLIB_HTTP_GUAVA` — Path to the executable running [Guava.java](Http/Guava.java) with Guava 33.4.8-jre as in [Http/peer.nix](Http/peer.nix). Http skips when unset
- `WEBLIB_SSE_PEER` — Path to the unpacked eventsource-parser 4.1.3 package containing `dist/index.js`. Sse skips when unset
- `WEBLIB_URI_PEER` — Path to the [C++ adapter](Uri/peer.cpp) built with uriparser 1.0.3 and nlohmann/json as in [Uri/peer.nix](Uri/peer.nix). Uri skips when unset
- `WEBLIB_JSON_SUITE` — JSONTestSuite’s `test_parsing` directory. JsonText skips when unset
- `WEBLIB_SCHEMA_SUITE` — Pinned archive. If unset, the runner downloads it with curl on first use and checks the hash
- `WEBLIB_POINTER_PEER` — Path to the C++ peer executable. When unset only the JavaScript comparison runs

[External test data licenses](../THIRD_PARTY_NOTICES.md#external-test-data)

## Running JSONTestSuite manually

The optional check uses a [pinned JSONTestSuite revision](https://github.com/nst/JSONTestSuite/tree/1ef36fa01286573e846ac449e8683f8833c5b26a/test_parsing). On Linux we used a 256 MiB stack limit for the test process to accommodate deep nesting.

```sh
suite=$(mktemp -d)
rev=1ef36fa01286573e846ac449e8683f8833c5b26a
git -C "$suite" init -q
git -C "$suite" fetch --depth=1 https://github.com/nst/JSONTestSuite.git "$rev"
git -C "$suite" checkout -q FETCH_HEAD -- LICENSE test_parsing
WEBLIB_JSON_SUITE="$suite/test_parsing" lake test -- JsonText
```

The [runner](JsonText/Suite.lean) passes bytes directly to the parser. All 95 `y_` and 188 `n_` outcomes matched. Of 35 discretionary `i_` inputs, 21 were accepted and 14 rejected. Without `WEBLIB_JSON_SUITE`, `lake test` builds the runner and reports this comparison as skipped. Supplying a nonexistent directory fails the check.

## JSON Schema comparison settings

```sh
lake test -- JsonSchema
```

The [runner](JsonSchema/suite.mjs) selects 2020-12 cases from the top-level validation files and selected numeric cases in a [pinned upstream suite](https://github.com/json-schema-org/JSON-Schema-Test-Suite/tree/b529d5fbf5e200f4723c3a7f895ca1e8aeb07572/validation). It permits untagged groups and the `format-annotation` tag. Decimal precision is preserved in the requests to the native executable.

The comparison uses known schemas, skips regex lexical checks and uses [Node.js RegExp](JsonSchema/regex.mjs) for search. A separate [format comparison](JsonSchema/suite.mjs) matched 234 assertions for six formats.

The [comparison program](JsonSchema/Document.lean) uses a depth bound of 128 and takes external resources from the fixtures. The theorem `judgment_iff` guarantees some sufficient depth whenever a derivation exists. The required depth can vary with the input.

### Updating the fixtures

[Known CLI gaps](JsonSchema/unsupported.json) are file names and zero-based indices into the pinned files' original `/tests` arrays, before filtering. All selected cases run. A newly unsupported group fails with its location. New support passes when it matches upstream. Remove that index from the list to protect the improvement against future regressions. Review the indices when changing the upstream revision.

## Adding a comparison

Follow the [external comparison policy](../policy/interop.md) for exit codes (`0`, `77`, non-zero), active peer API selection, unbiased domain generators, pure-agreement PBT, minimal 1-line divergence reproducers (`divergences`), deterministic `WEBLIB_SEED` handling, counterexample shrinking, [`policy/peers.json`](../policy/peers.json) registration and `observations` peer attribution (`implementation` vs. uncredited `model`).

Add a `peer.nix` next to `check.sh`, as in the [Greeting example](Greeting/peer.nix). List runtimes in `packages` and any pinned fixture paths in `env`. Abnf, Http, Uri and Sse share the [abnf 2.5.1 pin](peers/abnf-2.5.1.nix) and each declares Python.

The [runner](../tools/WeblibTest.lean) discovers `<subject>/check.sh` directly under this directory and runs it with Bash from the repository root. The [smallest example](Greeting/check.sh) builds its executable and calls a comparison in two lines. Optionally print rows of the form `| comparison | result | scope |` to stdout on success.
