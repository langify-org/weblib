# Running and interpreting external comparisons

[Weblib](../README.md) · [日本語](README.ja.md) · [What to prove](../docs/principles.md)

These comparisons run Weblib executables against other implementations, models and published examples. To reproduce the [case counts](../docs/progress/comparisons.md), run the following at the repository root on Linux. Nix pins the tools and test data.

```sh
nix run .#coverage > coverage.md
```

The [progress report](../standards/README.md) also counts which conditions the generated inputs reached. The report below lists results by comparison and counts passed, skipped and failed suites. Build logs and a breakdown of unsupported features go to stderr.

| Name | What is observed | External dependencies |
| --- | --- | --- |
| [Abnf](Abnf/compare.mjs) | Source acceptance and word membership under generated grammars | [Python abnf 2.5.1](https://pypi.org/project/abnf/2.5.1/) |
| [Greeting](Greeting/batch.mjs) | IDs, greeting, argument errors and silence on notification | Node.js |
| [JsonPointer](JsonPointer/keys.mjs) | Keys from the ABNF decoder and an independent model, distinguishing the empty path from rejection | Node.js and optional [C++](JsonPointer/keys.cpp) |
| [JsonRpc](JsonRpc/store.mjs) | The [sequential store](../examples/JsonRpc/Store.lean) and a state transition model, including updates by notifications | Node.js |
| [JsonSchema](JsonSchema/suite.mjs) | Document evaluation and the CLI on the same upstream cases, plus separate format assertions | Node.js regex search and a [pinned archive](JsonSchema/upstream.json) |
| [JsonText](JsonText/Suite.lean) | Byte acceptance and rejection, recording discretionary cases separately | [JSONTestSuite](https://github.com/nst/JSONTestSuite) |
| [Uri](Uri/compare.mjs) | Syntax, component boundaries, resolution, comparison and application decisions | [uriparser 1.0.3](https://uriparser.github.io/), Python abnf 2.5.1 and the Python standard library |
| [Sse](Sse/compare.mjs) | Wire grammar, decoding, per-chunk callbacks and committed ID, final state | [eventsource-parser 4.1.3](https://www.npmjs.com/package/eventsource-parser/v/4.1.3), Node.js, Python abnf 2.5.1 |

## Replaying differential property tests

[Lean generates and shrinks inputs](WeblibInterop.lean). Node.js sends them to the executable and compares the results.

- [Abnf](Abnf/Generate.lean) generates 640 inputs. Compare raw rulelists without newline repair, including prose, recursion and invalid syntax. For closed, finitely expandable grammars compare distinguishing words too. The Python visitor misreads a comment next to `=` as an extension, so that form is compared at the syntax layer. Folds inside expressions exercise word membership.
- [JsonPointer](JsonPointer/Generate.lean) generates 128 strings. The comparison distinguishes decoded key sequences, the empty path for the root and invalid syntax. Nix adds [nlohmann/json](JsonPointer/keys.cpp) as a peer. This comparison stops before looking up a document location.
- [JsonRpc](JsonRpc/Generate.lean) generates 48 batches of 1–24 elements each. Later `get` replies expose state changes. The model expects the sequential server’s reply order. The [protocol](../Spec/JsonRpc/Batch/Defs.lean) allows permutations.
- [Sse](Sse/Generate.lean) generates 1,024 byte streams and chunk boundaries. [Python](Sse/wire.py) checks strict UTF-8 and the producer grammar. Node’s `TextDecoder` and `MIMEType` check decoding and MIME essence. Compare eventsource-parser callbacks and committed IDs after each chunk, including splits inside BOM and CRLF. Check the numeric retry callback and recover the exact decimal value with `BigInt`. The model takes the origin and closed flag as inputs. It runs without a browser.
- [Uri](Uri/Generate.lean) generates 1,440 cases. [uriparser](Uri/peer.cpp) provides component ranges, resolution and normalization with original port spelling. [Python](Uri/peer.py) checks the grammar with abnf and uses standard codecs, address utilities and URL operations. The profile model covers the supplied registry, defaults, alias evidence, media and access rules. The IDNA fixture has one internationalized label. No live DNS or network requests.
  - The C library retains `/.` to serialize an authority-free path starting with `//`. Check that protective spelling before comparing the underlying components. The Python model separately covers cancellation at the start of a rootless path (`x:a/../b` yields `/b`) and case-insensitive scheme reuse (`X:g` against an `x` base). The C resolver drops the leading slash in the former case and compares scheme spellings literally in the latter.

Each suite starts at seed `20261221` by default. For a mismatch that reproduces in isolation, the runner removes characters or requests while the failure persists. Replay the reported seed on the same commit.

```sh
nix develop -c env WEBLIB_SEED=42 lake test -- Abnf
nix develop -c env WEBLIB_SEED=42 lake test -- JsonPointer
nix develop -c env WEBLIB_SEED=42 lake test -- JsonRpc
nix develop -c env WEBLIB_SEED=42 lake test -- Uri
nix develop -c env WEBLIB_SEED=42 lake test -- Sse
```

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

Use Lean 4.37.1, Bash, Node.js 24, GNU tar and gzip. Pass a name from the first table to select one suite.

```sh
lake test -- interop > coverage.md
lake test -- Greeting
WEBLIB_SEED=42 lake test -- JsonPointer
```

- `WEBLIB_ABNF_PEER` — Path to the abnf 2.5.1 wheel for Python 3. Abnf skips when unset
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

The [runner](../tools/WeblibTest.lean) discovers `<subject>/check.sh` directly under this directory and runs it with Bash from the repository root. The [smallest example](Greeting/check.sh) builds its executable and calls a comparison in two lines. Each subject chooses its language, observations and inputs.

Report the cases run and any exclusions. Return 0 for success, 77 for an unavailable optional dataset and a different nonzero code for discrepancies or execution failures. The runner counts suites by outcome.

Optionally print rows of the form `| comparison | result | scope |` to stdout. Only successful suites contribute rows. Otherwise the runner shows the suite name and outcome.
