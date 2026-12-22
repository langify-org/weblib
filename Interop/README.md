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
| [Greeting](Greeting/batch.mjs) | IDs, greeting, argument errors and silence on notification | Node.js |
| [JsonPointer](JsonPointer/keys.mjs) | Keys from the ABNF decoder and an independent model, distinguishing the empty path from rejection | Node.js and optional [C++](JsonPointer/keys.cpp) |
| [JsonRpc](JsonRpc/store.mjs) | The [sequential store](../examples/JsonRpc/Store.lean) and a state transition model, including updates by notifications | Node.js |
| [JsonSchema](JsonSchema/suite.mjs) | Document evaluation and the CLI on the same upstream cases, plus separate format assertions | Node.js regex search and a [pinned archive](JsonSchema/upstream.json) |
| [JsonText](JsonText/Suite.lean) | Byte acceptance and rejection, recording discretionary cases separately | [JSONTestSuite](https://github.com/nst/JSONTestSuite) |
| [Uri](Uri/compare.mjs) | Syntax, component boundaries, resolution, comparison and application decisions | [uriparser 1.0.3](https://uriparser.github.io/), Python abnf 2.5.1 and the Python standard library |
| [Http](Http/compare.mjs) | Field grammar, list and media type readings, recovery and message policies | Python abnf 2.5.1, Node HTTP, Headers, MIMEType and an independent JavaScript model |
| [HttpTarget](HttpTarget/compare.mjs) | HTTP(S) references, origins, addressing, security policy | Python abnf, ipaddress, Node net.isIP, URL and JavaScript |
| [HttpMessage](HttpMessage/compare.mjs) | UTC dates, versions, exchange state and trailers | Python abnf, Node UTC Date and JavaScript |
| [HttpRepresentation](HttpRepresentation/compare.mjs) | Representation selection, coding, lengths, locations and language tags | Python abnf, Node zlib, BigInt, URL and JavaScript |
| [HttpMethods](HttpMethods/compare.mjs) | Method properties, actions, retries, Allow, Max-Forwards and tunnels | Python abnf, Node HTTP METHODS and JavaScript |
| [HttpRouting](HttpRouting/compare.mjs) | Routes, Connection, Via and Upgrade | Python abnf and JavaScript |
| [HttpContext](HttpContext/compare.mjs) | Context, contacts, URI disclosure and transfer preferences | Python abnf, Node URL and JavaScript |
| [HttpStatus](HttpStatus/compare.mjs) | Status classes, success, header requirements and redirects | Python abnf, HTTPStatus and urllib, Node HTTP and Fetch, JavaScript |
| [HttpError](HttpError/compare.mjs) | Failure causes, diagnostics and retry | Python abnf, Node HTTP and Fetch, JavaScript |
| [Sse](Sse/compare.mjs) | Wire grammar, decoding, per-chunk callbacks and committed ID, final state | [eventsource-parser 4.1.3](https://www.npmjs.com/package/eventsource-parser/v/4.1.3), Node.js, Python abnf 2.5.1 |

## Replaying differential property tests

[Lean generates and shrinks inputs](WeblibInterop.lean). Node.js sends them to the executable and compares the results.

- [Abnf](Abnf/Generate.lean) sends each of 640 rulelists to both Lean editions without newline repair. The [Python adapter](Abnf/peer.py) checks RFC 5234 syntax with `rfc5234.Rule` and the update with `ABNFGrammarRule`. Only the update accepts `%i` and `%s`. For accepted closed grammars both runs use the same Python visitor to test words. Prose, recursion, malformed rules and comments around `=` exercise syntax only. The visitor treats some such comments as extensions.
- [JsonPointer](JsonPointer/Generate.lean) generates 128 strings. The comparison distinguishes decoded key sequences, the empty path for the root and invalid syntax. Nix adds [nlohmann/json](JsonPointer/keys.cpp) as a peer. This comparison stops before looking up a document location.
- [JsonRpc](JsonRpc/Generate.lean) generates 48 batches of 1–24 elements each. Later `get` replies expose state changes. The model expects the sequential server’s reply order. The [protocol](../Spec/JsonRpc/Batch/Defs.lean) allows permutations.
- [Http](Http/Generate.lean) generates 1,024 cases, including nested comments, arbitrary octets, quoted delimiters, order changes, separate sections and resource limits. [Python](Http/grammar.py) uses the RFC 9110 grammar distributed with abnf. [JavaScript](Http/model.mjs) separately scans octets and interprets the input with the supplied policies.
- [HttpTarget](HttpTarget/Generate.lean) checks 768 generated cases. Compare relative paths in the shared URL domain, reference identity bytes and the independent model's component and authorization decisions. Supply trust and service identity evidence explicitly. No network or TLS handshakes.
- [HttpMessage](HttpMessage/Generate.lean) generates 1,024 exchanges with clock, version support, request history and trailer policies. Compare calendar dates, IMF serialization, leap-day evidence, both sides of the RFC 850 fifty-year boundary and the absence of a content stream versus an empty stream. Transfer chunks are already deframed.
- [HttpRepresentation](HttpRepresentation/Generate.lean) compares 1,024 generated inputs. Use noncommuting byte markers for the abstract coding stack. Independently check zlib wrapping versus raw DEFLATE and gzip CRC failures using Node on generated octets. Compress, gzip and deflate are external codecs. HTTP does not implement their internals here. The tag check covers syntax, without a live language registry.
- [HttpMethods](HttpMethods/Generate.lean) generates 1,152 cases. Node’s method list distinguishes the eight standard spellings from generated unknown and case-modified forms. Independent code uses an effect table, arithmetic and list projections to check service policies. Cache admissibility, sensitivity, authentication and application effects are fixture inputs. TRACE reflects a structured message before serialization.
- [HttpRouting](HttpRouting/Generate.lean) generates 1,536 ordered messages and forwarding plans. The grammar peer checks Connection, Via and Upgrade. Separate models check both sections after removal, history including comment text, advice about combining hops, and layer order and continuity at an upgrade.
- [HttpContext](HttpContext/Generate.lean) generates 1,536 request heads, identification fields, URI references, TE members and exact weights. Compare grammar against abnf, common reference resolution against Node URL, and timing, disclosure, product lists and preference semantics against independent rules. For `//@x`, WHATWG URL removes empty userinfo and adds a slash. Only the model checks the original RFC 3986 spelling in that case.
- [HttpStatus](HttpStatus/Generate.lean) generates 2,048 status numbers, response sequences, representation metadata and redirect plans. Compare three digits against abnf, shared classes against HTTPStatus, redirect choices against urllib without sending requests, and successful/redirect responses against Node. A separate model validates the status vocabulary, fallback, body rules, updates and complete header projections.
- [HttpError](HttpError/Generate.lean) generates 1,024 sets of failure observations. Compare Allow, Content-Length and Upgrade with abnf, error number recognition with Node, and all 26 failure witnesses plus challenge direction, reporting and retry conditions with a JavaScript model.
- [Sse](Sse/Generate.lean) generates 1,024 byte streams and chunk boundaries. [Python](Sse/wire.py) checks strict UTF-8 and the producer grammar. Node’s `TextDecoder` and `MIMEType` check decoding and MIME essence. Compare eventsource-parser callbacks and committed IDs after each chunk, including splits inside BOM and CRLF. Check the numeric retry callback and recover the exact decimal value with `BigInt`. The model takes the origin and closed flag as inputs. It runs without a browser.
- [Uri](Uri/Generate.lean) generates 1,440 cases. [Node.js](Uri/compare.mjs) launches the C++ and Python peers separately and compares normalization directly with C++. Models that consume components receive them alongside the original input. [uriparser](Uri/peer.cpp) provides component ranges, resolution and normalization with original port spelling. [Python](Uri/peer.py) checks the grammar with abnf and uses standard codecs, address utilities and URL operations. The profile model covers the supplied registry, defaults, alias evidence, media and access rules. The IDNA fixture has one internationalized label. No live DNS or network requests.

Each suite starts at seed `20261221` by default. For a mismatch that reproduces in isolation, the runner removes characters or requests while the failure persists. Replay the reported seed on the same commit.

```sh
nix develop .#abnf -c env WEBLIB_SEED=42 lake test -- Abnf
nix develop .#jsonpointer -c env WEBLIB_SEED=42 lake test -- JsonPointer
nix develop .#jsonrpc -c env WEBLIB_SEED=42 lake test -- JsonRpc
nix develop .#uri -c env WEBLIB_SEED=42 lake test -- Uri
nix develop .#sse -c env WEBLIB_SEED=42 lake test -- Sse
nix develop .#http -c env WEBLIB_SEED=42 lake test -- Http
nix develop .#httptarget -c env WEBLIB_SEED=42 lake test -- HttpTarget
```

### A difference in the ABNF peer

For `x = <a date>` followed by CRLF, Python abnf 2.5.1’s `rfc5234.Rule` rejects the rulelist. Its `element` omits `prose-val`, which [RFC 5234 §4](https://www.rfc-editor.org/rfc/rfc5234.html#section-4) allows. For unprefixed prose we therefore compare both modes with the common production in `ABNFGrammarRule`. The [fixed example](../examples/Abnf.lean) checks both Lean editions separately. The two Python entry points belong to one library.

### URI comparison boundaries

For `/.//g` against `x:/a`, uriparser adds `/.` to preserve an authority-free path starting with `//` during serialization. [The adapter](Uri/peer.py) checks that spelling before comparing components. The C resolver drops the leading slash for `x:a/../b` and compares the spelling of `X:g` and an `x` base literally. We use a [Python model](../docs/progress/comparisons.md#obs-Uri.rootless) for rootless cancellation and case-insensitive scheme reuse.

### HTTP fields

Node HTTP validates names and the field-value alphabet. The adapter checks endpoints for SP and HTAB. Fetch Headers observes the comma-SP view of valid fields and separate Set-Cookie values. The independent model checks singleton conflicts, other separators, list budgets, forwarding exceptions and size policy. It treats the registration tables, safety context, content coding state and MIME part breaks as inputs. The tests use no network or content sniffer.

For `a/b;x=1;X=2`, Node 24.22.3 `new MIMEType(s).params` retains only `x=1`. [RFC 9110 §5.6.6](https://www.rfc-editor.org/rfc/rfc9110.html#section-5.6.6) admits both occurrences and leaves value semantics to the definition. Compare the first value per name and the essence with Node on syntactically valid inputs. The [model](Http/model.mjs) checks every occurrence and the [regression](../examples/Http.lean) keeps both. Node's permissive MIME parser does not decide HTTP syntax.

### Numeric registered names

Python abnf 2.5.1 rejects `Rule("Host").parse_all("0.0.0.01")` at offset 7. A prefix matches IPv4, but the **whole** host only matches `reg-name` under [RFC 3986 §3.2.2](https://www.rfc-editor.org/rfc/rfc3986.html#section-3.2.2) and [RFC 9110 §7.2](https://www.rfc-editor.org/rfc/rfc9110.html#section-7.2). The [adapter](HttpTarget/compare.mjs) checks this peer rejection for generated numeric names with leading zeros in the final component. Only those Host and URI readings use the JavaScript recognizer instead. The [fixed case](../examples/HttpTarget.lean) preserves the name.

### SSE comparison boundaries

`lake exe progress verify` checks the [grammar fixture](Sse/stream.abnf) against the HTML snapshot. The [runner](Sse/SseSuite.lean) restores CRLF and compiles it under both ABNF editions. It requires a single matching grammar and compares its acceptance with `validWire` on every generated input. This cross-check shares Weblib’s ABNF machinery. The independent producer check uses [Python](Sse/wire.py).

The [JavaScript model](Sse/compare.mjs) supplies the final URL’s origin and the closed state. It pairs each numeric retry callback with an exact `BigInt` parsed from the line. The callback alone cannot distinguish `9007199254740993` from its rounded value. [Fixed regression cases](../examples/Sse.lean) run with the Lean examples and earn no generated hits.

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

Use Lean 4.37.1 and Bash. All suites except JsonText use Node.js 24. Abnf, Uri and Sse also use Python 3. JsonSchema uses GNU tar and gzip. Pass a name from the first table to select one suite.

```sh
lake test -- interop > coverage.md
lake test -- Greeting
WEBLIB_SEED=42 lake test -- JsonPointer
```

- `WEBLIB_ABNF_PEER` — Path to the abnf 2.5.1 wheel for Python 3. Abnf, Uri, every Http suite and Sse skip when unset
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

Follow the [external comparison policy](../policy/interop.md) for exit codes (`0`, `77`, non-zero), deterministic `WEBLIB_SEED` handling, counterexample shrinking and `observations` peer attribution (`implementation` vs. `model`).

Add a `peer.nix` next to `check.sh`, as in the [Greeting example](Greeting/peer.nix). List runtimes in `packages` and any pinned fixture paths in `env`. Abnf, Uri and Sse share the [abnf 2.5.1 pin](peers/abnf-2.5.1.nix) and each declares Python.

The [runner](../tools/WeblibTest.lean) discovers `<subject>/check.sh` directly under this directory and runs it with Bash from the repository root. The [smallest example](Greeting/check.sh) builds its executable and calls a comparison in two lines. Optionally print rows of the form `| comparison | result | scope |` to stdout on success.
