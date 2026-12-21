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
| [JsonPointer](JsonPointer/python.py) | Keys from the ABNF decoder and an independent model, distinguishing the empty path from rejection | Python |
| [JsonRpc](JsonRpc/store.py) | The [sequential store](../examples/JsonRpc/Store.lean) and a state transition model, including updates by notifications | Python |
| [JsonSchema](JsonSchema/suite.py) | Document evaluation and the CLI on the same upstream cases, plus separate format assertions | Python, Node.js regex search and a [pinned archive](JsonSchema/upstream.json) |
| [JsonText](JsonText/Suite.lean) | Byte acceptance and rejection, recording discretionary cases separately | [JSONTestSuite](../docs/json/implementation.md) |

Use Python 3.10+ and Node.js (tested with 24). JsonSchema downloads and verifies the archive on first use. To work offline, set `WEBLIB_SCHEMA_SUITE` to the same archive. JsonText runs when `WEBLIB_JSON_SUITE` points to the `test_parsing` directory.

## Reading a result

Each run writes the table and totals to stdout, with build logs and unsupported features on stderr. Each comparison has its own denominator, so there is no overall score.

[JSON Schema formats](../Spec/JsonSchema/Formats.lean) illustrate three distinct questions.

| Question | Answer for this revision |
| --- | --- |
| What is proved? | Acceptance is equivalent to the corresponding grammar for each checker, via `StringFormat.correct`. |
| Which formats are available? | 3 of the 19 names in the pinned corpus. URI, URI reference and JSON Pointer. |
| How many cases were compared? | 106 of 810 matched. The other 704 are unsupported. |

The [comparison executable](JsonSchema/Formats.lean) receives every `format-assertion` case and returns `null` for an unsupported name. This distinguishes missing support from a correct rejection (`false`). Adding a checker and its proof to `provedFormats` includes its cases on the next run.

- Counts describe the observations in each comparison. For example, document evaluation covers 1,392 schema cases. The CLI handles 920 of those and reports 472 as unsupported. These counts say nothing about the proportion of the entire standard formalized.
- [Differential property tests](pbt.py) start a separate random sequence for each subject. A disagreement prints the seed and reduced input. Set `WEBLIB_SEED` on the same revision and Python environment to reproduce it.
- A discrepancy calls for reviewing the clause and the observation. For example, the sequential store preserves reply order while the [JSON-RPC contract](../Spec/JsonRpc/Batch/Defs.lean) allows permutations.

## Adding a comparison

The [runner](../tools/WeblibTest.lean) discovers `<subject>/check.sh` directly under this directory and runs it with Bash from the repository root. The [smallest example](Greeting/check.sh) builds its executable and calls a comparison in two lines. Each subject chooses its language, observations and inputs.

Report the cases run and any exclusions. Return 0 for success, 77 for an unavailable optional dataset and a different nonzero code for discrepancies or execution failures. The runner counts suites by outcome.

Optionally print rows of the form `| comparison | result | scope |` to stdout. Only successful suites contribute rows. Otherwise the runner shows the suite name and outcome.
