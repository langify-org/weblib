# External comparisons and differential PBT

[Normative policies](README.md) · [日本語](interop.ja.md) · [Coverage rules](coverage.md) · [Architecture and trust](trust.md) · [Running comparisons](../Interop/README.md)

Lean's kernel verifies that a `Decide/` decision procedure has identical extension (`↔`) to a `Spec/` definition, not that the `Spec/` definition matches the standard's prose. Weblib uses external comparisons and differential property-based testing (PBT) under `Interop/` to test `↔`-verified decision procedures against independent external implementations and published test corpora. Read these rules alongside the [epistemic rule categories](README.md#epistemic-status-of-rules) and the [five residual audit holes](trust.md#residual-audit-holes-what-mechanical-checks-do-not-close). See [`Interop/README.md`](../Interop/README.md) for local commands and suite-by-suite replay guides.

## Runner contract and exit codes

`[Soundness Invariant]` [`tools/WeblibTest.lean`](../tools/WeblibTest.lean) discovers every `Interop/<Subject>/check.sh` script and executes it from the repository root with `bash -euo pipefail`.

Each suite defines its runtimes in `packages` and any fixture paths in `env` in a `peer.nix` beside `check.sh`. [Nix discovery](../Interop/default.nix) keeps those environments separate even during a full run. Each suite declares only the runtimes directly required by its own peers.

| Exit code | Meaning | Report publication (`lake exe progress write` / `check`) |
| ---: | --- | --- |
| `0` | All comparisons in the suite matched | Permitted when every discovered suite exits `0` |
| `77` | Optional external peer or dataset unavailable in an unpinned local checkout | Blocked (`incomplete comparison run`; Nix pins all peers so CI never skips) |
| Any other non-zero (`1`–`76`, `78`–`255`) | Behavioral mismatch against a peer, invalid configuration or execution error | Blocked; fails `lake test` and CI immediately |

- On exit `0`, a suite MAY print Markdown table rows of the form `| comparison | result | scope |` to `stdout`. Diagnostic logs, build output and unsupported-feature breakdowns MUST go to `stderr` (or non-table lines that the runner forwards to `stderr`).
- Supplying an explicit path to a nonexistent dataset or peer binary MUST fail with a non-`77` error rather than silently skipping.

## Seeds, shrinking and counterexamples

- **`[Soundness Invariant]` Deterministic seeds.** Differential suites MUST read `WEBLIB_SEED` when set and default to the repository's pinned seed (`20261221` during `nix flake check` and `lake exe progress write`) so observation counts are reproducible on the same commit.
- **`[Structural Heuristic]` Replay and shrinking.** An unexpected mismatch MUST fail with a nonzero exit code other than `77`. Report the seed and replay instructions. When a failure reproduces in isolation, shrink the input while preserving the same discrepancy. For a batch-only failure, retain the order and state needed to replay the batch, as indicated by `batch failure` in the [shared driver](../Interop/WeblibInterop.lean).
- **`[Structural Heuristic]` Separate generated inputs from fixed corpora and forbid generator/oracle collusion.** Keep generated differential PBT inputs separate from published test suites (such as `JSONTestSuite` or `JSON-Schema-Test-Suite`) and fixed regression examples in `examples/`. Only generated inputs that pass differential agreement comparison may record `pbt` observation hits; observation predicates MUST test actual structural branches exercised by the input or result rather than generator tags or a single literal fixture string, and comparison scripts MUST NOT hard-code simplified parsers tailored to a narrow template in the generator.

## Peer API selection, unbiased generators and pure agreement (`[Structural Heuristics]`)

The following three rules are **auditability heuristics**—they do not by themselves prove semantic completeness, and contributors should never distort `Spec/` to force-fit them, instead keeping comparisons transparent so human and AI reviewers can inspect what was actually tested:

1. **`[Structural Heuristic]` One active, idiomatic peer API per capability.** Choose mature, actively maintained third-party APIs. Do NOT pair a deprecated or buggy legacy API with a modern API via regex workarounds or routing branches in adapter glue when the modern API or another reviewed peer covers the capability directly.
2. **`[Structural Heuristic]` Few unbiased domain generators — no peer-tailored `kind` proliferation.** Write clean domain generators (exercising the standard's full grammar and edge cases) rather than splitting generation into dozens of narrow `kind` lanes pre-filtered to avoid peer quirks. When an external peer has a narrower contract (for example, exposing a key-value map that requires unique parameter names, or implementing MIME or WHATWG rather than HTTP), gate that peer check on one explicit structural condition rather than tailoring the generator.
3. **`[Structural Heuristic]` Keep differential PBT pure agreement; isolate divergences as minimal 1-line reproducers.** Generated PBT runs check agreement (`Weblib == Peer`) on each peer's applicable domain, and observation predicates test actual structural branches exercised by the input or result rather than generator tags alone. Do NOT generate random batches to reverse-assert that a peer fails or exhibits a bug (which locks in third-party bugs and obscures what is actually compared). Instead, verify known differences with fixed, minimal 1-line reproducers (earning zero generated PBT hits) and record them in `divergences`.

## Reviewed peer registry, `↔` decisions and attribution (`[Soundness Invariants]`)

Suites record reached conditions through [`observations(suite, inputs, ...groups)`](../Interop/observations.mjs) **only after** all peer comparisons in that run succeed.

1. **`[Soundness Invariant]` Kernel-checked `↔` bridge requirement.** A document can earn external-peer `Interop` credit only when it declares audited `↔` decision theorems in `decisions` (verified by [`WeblibAudit.lean`](../tools/WeblibAudit.lean) and [`Evidence.lean`](../tools/Progress/Evidence.lean)), preventing a stronger one-way implementation from masking a weak `Spec`.
2. **`[Soundness Invariant]` Prioritize mature external peers and register them in [`policy/peers.json`](peers.json).** Every third-party implementation credited in differential PBT MUST be registered in `policy/peers.json` with its stable `id`, `name`, `url`, `license`, Nix `pin` file and authorized `suites`. Search for mature external libraries or runtimes before writing an in-repository `model`; `lake exe progress check` rejects both unreviewed peer IDs and unused suite grants in `policy/peers.json`.
3. **`[Soundness Invariant]` Group by the source of the expected answer.** Each group passed to `observations` MUST identify whether expected results for its `predicates` come from:
   - `implementation` (paired with `peers: ["<id>", ...]` from `policy/peers.json`): an existing third-party library, compiler or runtime (for example `uriparser 1.0.3`, `Python abnf 2.5.1`, `nlohmann/json`, `eventsource-parser 4.1.3`, Node.js `TextDecoder`),
   - `model` (with no `peers` list): an in-repository reference model written specifically for comparison (for example `Interop/JsonRpc/store.mjs`), which is reported for transparency but **earns zero `Interop` coverage credit**, or
   - both `implementation` (with `peers`) and `model` when both check the same observation on every counted input.
4. **Adapter language does not determine peer kind.** Credit the component that actually computes the expected verdict, not the glue script invoking it. Each observation key (`Suite.condition`) MUST appear in at most one group per suite, and hit counts MUST NOT exceed the suite's sample count.

## Observation boundaries, `divergences` and residual comparison holes

- **`[Residual Audit Hole]` State observation boundaries and audit adapter projections.** Kernel `↔` checks stop at the Lean `Decide/` boundary: if `Interop/<Subject>/*.lean` or `compare.mjs` drops fields or normalizes both sides lossily, or if a comparison checks only a sub-aspect (for example, JSON Pointer key decoding vs. document lookup), defects outside the compared projection remain untested. Document what each comparison observes and excludes, and never claim `Interop` credit for clauses outside the observed boundary. Also distinguish **functional equality** (`eval x == peer x`, which rules out every `y' ≠ peer x`) from **positive membership on discretionary relations** (`check x (peer x) == true`, which only tests `Peer ⊆ Spec` and cannot detect an overly loose `Spec`).
- **Exercise edition differences.** When Weblib models multiple editions or profiles (such as RFC 5234 vs. RFC 7405 case-sensitive string literals in ABNF), differential generators MUST exercise inputs that separate the editions and check each edition against an appropriate peer entry point.
- **Record peer bugs and contract boundaries in structured `divergences` without corrupting `Spec`.** When a third-party peer disagrees with Weblib, DO NOT weaken `Spec` or `Decide` to match the peer and DO NOT silently filter the input out of the generator. Verify the clause in the pinned source text and record an entry in the inventory's `divergences` list with all six required fields:
  - `peer`: reviewed peer ID from [`policy/peers.json`](peers.json) used by a declared comparison suite for the document,
  - `section`: section ID (containing rules) in the inventory,
  - `kind`: `"bug"` when the peer deviates from its own target standard, or `"contract"` when the peer implements a different standard or recovery profile (such as MIME RFC 2045/2231, WHATWG Fetch/MIMESniff, or lenient recovery),
  - `input`: concrete minimal reproducer input string,
  - `theorem`: audited public `Spec` theorem proving the standard's reading on that reproducer,
  - `note`: concise summary of the observed difference.
  Verify the known discrepancy with a fixed, minimal 1-line reproducer (in `examples/` or a dedicated regression check in `Interop/` that earns zero generated PBT hits). Document the reproducer and governing clause in [`Interop/README.md`](../Interop/README.md). Each document report (`docs/progress/<id>.md`) renders `divergences` as a primary review table (**Peer divergences and contract boundaries**), `README(.ja).md` summarizes peer and divergence counts per standard, and [`docs/progress/comparisons.md`](../docs/progress/comparisons.md) folds raw per-observation hit counts under `<details>`.
- **`[Soundness Invariant]` Pin and license external artifacts.** All peers, wheels, tarballs and test corpora used in CI MUST be pinned by cryptographic hash in `Interop/<Subject>/peer.nix` with no live network access during comparisons, and their licenses MUST be recorded in [`THIRD_PARTY_NOTICES.md`](../THIRD_PARTY_NOTICES.md#external-test-data) under the [trust policy](trust.md#source-material-and-third-party-rights).
