# External comparisons

[Weblib](../README.md) · [日本語](README.ja.md) · [What to prove](../docs/principles.md)

Run `lake test -- interop` from the repository root to see which comparisons ran and which were skipped. Select one by the name in the table.

```sh
lake test -- interop > coverage.md
lake test -- Greeting
WEBLIB_SEED=42 lake test -- JsonPointer
```

| Name | What is observed | External dependencies |
| --- | --- | --- |
| [Greeting](Greeting/batch.mjs) | IDs, greeting, argument errors and silence on notification | Node.js |
| [JsonPointer](JsonPointer/keys.mjs) | Keys from the ABNF decoder and an independent model, distinguishing the empty path from rejection | Node.js + [C++](JsonPointer/keys.cpp) |
| [JsonRpc](JsonRpc/store.mjs) | The [sequential store](../examples/JsonRpc/Store.lean) and a state transition model, including updates by notifications | Node.js |
| [JsonSchema](JsonSchema/suite.mjs) | Document evaluation and the CLI on the same upstream cases, plus separate format assertions | Node.js regex search and a [pinned archive](JsonSchema/upstream.json) |
| [JsonText](JsonText/Suite.lean) | Byte acceptance and rejection, recording discretionary cases separately | [JSONTestSuite](../docs/json/implementation.md) |

On Linux, run these commands at the repository root. Nix pins both datasets and the comparison tools.

```sh
nix run .#coverage > coverage.md
nix run .#jsonschema
nix develop -c lake test -- JsonPointer
```

[Lean](WeblibInterop.lean) generates pointers and batches and shrinks counterexamples. Node.js runs the executables and compares observations. With Nix, the same pointers also go to [nlohmann/json](JsonPointer/keys.cpp). We distinguish the root, decoded tokens and invalid syntax. Looking up a target in a document is outside this comparison.

Without Nix, use Bash, Node.js 24, GNU tar and gzip. JsonSchema downloads the archive with curl on first use and checks its hash. For offline use, set `WEBLIB_SCHEMA_SUITE` to the same archive. JsonText runs when `WEBLIB_JSON_SUITE` points to the `test_parsing` directory. Set `WEBLIB_POINTER_PEER` to the executable to include the C++ comparison.

## Reading a result

Each run writes the table and totals to stdout, with build logs and unsupported features on stderr. Each comparison has its own denominator, so there is no overall score.

[JSON Schema formats](../Spec/JsonSchema/Formats.lean) illustrate three distinct questions.

| Question | Answer for this revision |
| --- | --- |
| What is proved? | Acceptance is equivalent to the corresponding definition for each checker, via `StringFormat.correct`. |
| Which formats are available? | 6 of 19 in the pinned corpus, covering dates, UUIDs, URIs, URI references, JSON Pointers and relative JSON Pointers. |
| How many cases were compared? | 234 of 810 matched. The other 576 are unsupported. |

The [comparison executable](JsonSchema/Formats.lean) receives every `format-assertion` case and returns `null` for an unsupported name. This distinguishes missing support from a correct rejection (`false`). Adding a checker and its proof to `provedFormats` includes its cases on the next run.

- Counts describe the observations in each comparison. For example, document evaluation covers 1,392 schema cases. The CLI handles 920 of those and reports 472 as unsupported. These counts say nothing about the proportion of the entire standard formalized.
- [Differential property tests](WeblibInterop.lean) start a separate random sequence for each subject. A disagreement prints the seed and reduced input. Set `WEBLIB_SEED` on the same revision and Lean and Node.js versions to reproduce it.
- A discrepancy calls for reviewing the clause and the observation. For example, the sequential store preserves reply order while the [JSON-RPC contract](../Spec/JsonRpc/Batch/Defs.lean) allows permutations.

## Adding a comparison

The [runner](../tools/WeblibTest.lean) discovers `<subject>/check.sh` directly under this directory and runs it with Bash from the repository root. The [smallest example](Greeting/check.sh) builds its executable and calls a comparison in two lines. Each subject chooses its language, observations and inputs.

Report the cases run and any exclusions. Return 0 for success, 77 for an unavailable optional dataset and a different nonzero code for discrepancies or execution failures. The runner counts suites by outcome.

Optionally print rows of the form `| comparison | result | scope |` to stdout. Only successful suites contribute rows. Otherwise the runner shows the suite name and outcome.
