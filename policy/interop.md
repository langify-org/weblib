# External comparisons and differential property tests

[Policies](README.md) · [日本語](interop.ja.md) · [Run and replay](../Interop/README.md) · [Coverage](coverage.md)

An external comparison checks an observable result on specific inputs. A conformance theorem and a successful comparison answer different questions. Report them separately.

## Define the comparison

- Name the source edition and clause, the executable, the input representation and the exact observation. Describe conversions, supplied state, ordering, limits and excluded behavior. For example, comparing JSON Pointer keys ends before document lookup.
- Name each peer and version. Pin external tools and datasets in [Nix](../flake.nix), review [source terms](trust.md#source-material-and-third-party-rights) and document setup and replay in the [run guide](../Interop/README.md).
- Exercise both sides of each boundary, including differences between supported editions. Keep fixed regressions, published cases and generated inputs separate. Report discretionary outcomes and unsupported features separately from matches.
- A disagreement MUST fail the comparison. Preserve a reproducer, check the clause and explain any permitted choice. For a known peer limitation, record the affected version, minimal input, expected and observed results, source clause and exact scope of any substitute model or exclusion. Attribute those observations to the substitute. See the [ABNF example](../Interop/README.md#a-difference-in-the-abnf-peer).

## Suite interface

Add `Interop/<subject>/check.sh`. The [runner](../tools/WeblibTest.lean) invokes it from the repository root with `bash -euo pipefail`. The suite may choose its language. Build the executable and run the comparison as in [Greeting](../Interop/Greeting/check.sh).

| Script exit | Meaning |
| --- | --- |
| `0` | The comparisons ran and passed |
| `77` | An optional peer or dataset is unavailable. Explain the skip |
| Other nonzero | Mismatch, invalid configuration or execution failure |

Report case counts and exclusions. A suite MAY print `| comparison | result | scope |` rows to stdout. The runner includes rows from successful suites only and supplies a default row when needed. Send diagnostics to stderr. A local run can succeed with skips. Publishing progress requires every discovered suite to pass.

## Reproduce a generated failure

Differential property tests MUST support deterministic replay with `WEBLIB_SEED`. Keep the default and report seed at `20261221`. Record the commit, seed, suite, peer versions and replay command. Keep the failing input and the differing observations.

Use [the shared generator driver](../Interop/WeblibInterop.lean) where possible. Isolate the failing case and shrink it while preserving the failure. The driver retries deletions down to the suite’s minimum size or until no single deletion retains a failure. Check that the reduced case shows the same disagreement. If it only fails in a batch, retain the batch order and state needed to replay it.

## Attribute each observation

1. In the [inventory](../standards/inventory/), describe the suite in `comparisons`. Link each tested requirement to its `pbt` conditions as `Suite.condition`. Each condition must exercise the claimed observation.
2. After a successful comparison, call [`observations(suite, inputs, ...groups)`](../Interop/observations.mjs) once per recorded suite with generated inputs only. Group `predicates` by the source of the expected result. Give each condition a unique name within the suite.
3. Name an existing library or runtime under `implementation` and a separately written interpretation under `model`. Use both only when both check that condition, as in [JSON Pointer](../Interop/JsonPointer/keys.mjs). An adapter’s language does not identify the source. A check that shares Weblib’s logic cannot count as an independent model.
4. Use fresh observations. One input may satisfy several conditions. Every listed condition needs at least one hit for the requirement to count. See the [counting rules](coverage.md#read-a-result) for overlapping peers and untested requirements.
