# Running and interpreting external comparisons

[Weblib](../README.md) · [日本語](README.ja.md) · [What to prove](../docs/principles.md)

These comparisons run Weblib executables against other implementations, models and published examples. To reproduce the counts in the [README](../README.md), run the following at the repository root on Linux. Nix pins the tools and test data.

```sh
nix run .#coverage > coverage.md
```

The report lists results by comparison and counts passed, skipped and failed suites. Build logs and a breakdown of unsupported features go to stderr.

| Name | What is observed | External dependencies |
| --- | --- | --- |
| [Greeting](Greeting/batch.mjs) | IDs, greeting, argument errors and silence on notification | Node.js |
| [JsonPointer](JsonPointer/keys.mjs) | Keys from the ABNF decoder and an independent model, distinguishing the empty path from rejection | Node.js and optional [C++](JsonPointer/keys.cpp) |
| [JsonRpc](JsonRpc/store.mjs) | The [sequential store](../examples/JsonRpc/Store.lean) and a state transition model, including updates by notifications | Node.js |
| [JsonSchema](JsonSchema/suite.mjs) | Document evaluation and the CLI on the same upstream cases, plus separate format assertions | Node.js regex search and a [pinned archive](JsonSchema/upstream.json) |
| [JsonText](JsonText/Suite.lean) | Byte acceptance and rejection, recording discretionary cases separately | [JSONTestSuite](../docs/json/implementation.md) |

## Replaying differential property tests

[Lean generates and shrinks inputs](WeblibInterop.lean). Node.js sends them to the executable and compares the results.

- [JsonPointer](JsonPointer/Generate.lean) generates 128 strings. The comparison distinguishes decoded key sequences, the empty path for the root and invalid syntax. Nix adds [nlohmann/json](JsonPointer/keys.cpp) as a peer. This comparison stops before looking up a document location.
- [JsonRpc](JsonRpc/Generate.lean) generates 48 batches of 1–24 elements each. Later `get` replies expose state changes. The model expects the sequential server’s reply order. The [protocol](../Spec/JsonRpc/Batch/Defs.lean) allows permutations.

Each suite starts at seed `20261221` by default. For a mismatch that reproduces in isolation, the runner removes characters or requests while the failure persists. Replay the reported seed on the same commit.

```sh
nix develop -c env WEBLIB_SEED=42 lake test -- JsonPointer
nix develop -c env WEBLIB_SEED=42 lake test -- JsonRpc
```

## Counting published cases

[JSONTestSuite](../docs/json/implementation.md) specifies acceptance or rejection for 283 cases. It leaves 35 discretionary, so the runner records their outcomes separately.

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

- `WEBLIB_JSON_SUITE` — JSONTestSuite’s `test_parsing` directory. JsonText skips when unset
- `WEBLIB_SCHEMA_SUITE` — Pinned archive. If unset, the runner downloads it with curl on first use and checks the hash
- `WEBLIB_POINTER_PEER` — Path to the C++ peer executable. When unset only the JavaScript comparison runs

## Adding a comparison

The [runner](../tools/WeblibTest.lean) discovers `<subject>/check.sh` directly under this directory and runs it with Bash from the repository root. The [smallest example](Greeting/check.sh) builds its executable and calls a comparison in two lines. Each subject chooses its language, observations and inputs.

Report the cases run and any exclusions. Return 0 for success, 77 for an unavailable optional dataset and a different nonzero code for discrepancies or execution failures. The runner counts suites by outcome.

Optionally print rows of the form `| comparison | result | scope |` to stdout. Only successful suites contribute rows. Otherwise the runner shows the suite name and outcome.
