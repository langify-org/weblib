# Contributing to Weblib

[Weblib](README.md) · [日本語](CONTRIBUTING.ja.md) · [Normative policies](policy/README.md) · [Code of Conduct](CODE_OF_CONDUCT.md) · [Governance](GOVERNANCE.md) · [Security](SECURITY.md)

A contribution can start with a single clause. Identify the pinned edition and section, then express its rule and consequences in `Spec/`. Decision procedures (`Decide/`), sample applications (`examples/`) and external comparisons (`Interop/`) are optional extensions.

Before writing code, review the [normative policy index and epistemic rule categories](policy/README.md), [architecture, trust and residual audit holes](policy/trust.md), [Lean 4 coding conventions](policy/lean-style.md) and [reuse review](docs/records/reuse.md).

## Contribution tracks

Choose the track matching your change. Every track has a concise Definition of Done (DoD).

### Propose a target

1. Check the [selection policy](policy/scope.md) and [current targets](docs/progress/targets.md). If the needed edition is missing, open a proposal or PR with an HTTPS link to the source, a concrete question the specification answers across applications, a pair of cases a proof must distinguish, and any prerequisite specifications.
2. Follow the [milestone update procedure](policy/coverage.md#refresh-milestones). Put new standalone sources in [`standards/selected.json`](standards/selected.json) and thematic memberships in [`standards/collections.json`](standards/collections.json); run `refresh` only for a deliberate catalog update.

**DoD:** Distinct new document IDs are distinguished from existing IDs reused in another collection; no placeholder inventories, stub Lean files or dummy tests are added; `lake exe progress lint` passes and generated reports are updated.

### Formalizing a clause

1. Locate the pinned edition in the [target list](docs/progress/targets.md) and read the original text. Search for [existing definitions](docs/standards/README.md) (`lake exe progress find <id>`), consult the [citation survey](docs/standards/references.md) and check the [reuse review](docs/records/reuse.md).
2. Follow the [porting guide](docs/standards/porting.md), [type selection guide](docs/standards/reuse.md) and [Lean 4 style policy](policy/lean-style.md) to pick representations that do not collapse distinctions made by the source clause. For ABNF rules, [derive types and parsers from the grammar](docs/standards/abnf.md).
3. Register new `Spec/<Subject>.lean` libraries in [`lakefile.toml`](lakefile.toml) (`srcDir = "Spec"`) and [`Weblib.lean`](Weblib.lean), with a module header citing the pinned edition and sections.
4. When modifying a shared specification, run `lake exe progress dependents <id>` to inspect direct and indirect consumers across `uses` and `sourceRefs`, check Lean imports, and retain a distinguishing case in `examples/` (exercising both editions when two editions differ).
5. Record coverage in `standards/inventory/<id>.json` under the [coverage rules](policy/coverage.md), keeping cited declarations within the document's `modules` and `uses`, classifying non-protocol host/UI prose with `exclude` rather than disconnected flag predicates, and preserving untouched sections, open obligations and `rights` metadata. Record reusable general lemmas in [`docs/records/upstream.md`](docs/records/upstream.md) (`upstream.ja.md`).

**DoD:** `lake test -- spec` passes with zero `sorry` and only approved axioms; public declarations cited by inventories are non-`private`; denominators are intact (any split or excluded rule is explained in the PR); `lake exe progress lint` (and `verify` when pins or excerpts change) passes.

### Decision procedures (`Decide/`) and differential PBT (`Interop/`)

1. Place computable decision procedures under `Decide/<Subject>Decide.lean`, register the library in [`lakefile.toml`](lakefile.toml) (`srcDir = "Decide"`) and import it in [`WeblibDecide.lean`](WeblibDecide.lean). Register kernel-checked `↔` theorems (`{"function": ..., "spec": ..., "iff": ...}`) in `decisions` of `standards/inventory/<id>.json`; concrete sample applications that pick one permitted profile (such as `JsonRpcServer`) belong in `examples/`.
2. Add `check.sh` and `peer.nix` to `Interop/<Subject>/` and register third-party peers in [`policy/peers.json`](policy/peers.json) following the [external comparison policy](policy/interop.md) and [execution guide](Interop/README.md). Keep generated differential inputs separate from fixed corpora and `examples/`, honor `WEBLIB_SEED`, fail with shrunk counterexamples on mismatch, cite reviewed `peers` IDs on `implementation` observations (in-repository `model` scripts earn `0%` `Interop` credit), and record peer bugs or separate-contract boundaries in `divergences` with minimal reproducer `input`s and `Spec` witness theorems.

**DoD:** `lake test -- proofs`, the relevant `lake test -- <Subject>` suite, `nix develop .#interop -c lake exe progress write` and `nix flake check` all pass with `0 skipped, 0 failed`, and the [five residual audit holes](policy/trust.md#residual-audit-holes-what-mechanical-checks-do-not-close) have been checked.

### Documentation, translations and meta / TCB changes

1. Place explanatory guides in [`docs/`](docs/README.md) and point-in-time reuse or upstream notes in [`docs/records/`](docs/records/reuse.md).
2. **Separate meta / TCB PRs from standards work.** Normative rules (`policy/*.md`), verifier logic (`tools/`, except registering a target import in `tools/AuditAll.lean`), sandbox harnesses (`flake.nix`, `Interop/default.nix`, `Interop/observations.mjs`, `Interop/WeblibInterop.lean`), `AGENTS.md` and `.github/` form Weblib's audit TCB (see [two-plane separation](policy/README.md#two-planes-ordinary-standards-work-vs-audit-tcb)). Never alter TCB files to green-light a specification PR; propose rule or tooling changes in standalone PRs with corresponding [Lean tests](tools/Tests/) (for example `lake lean tools/Tests/Progress.lean`).

**DoD:** All relative links and heading anchors resolve, unit tests pass, and both English (`*.md`) and Japanese (`*.ja.md`) files are updated together.

## Generated files and merge conflicts

- **Never hand-edit generated outputs.** [`docs/progress/`](docs/progress/) and the block between `<!-- progress:start -->` and `<!-- progress:end -->` in [`README.md`](README.md) and [`README.ja.md`](README.ja.md) are generated deterministically by `nix develop .#interop -c lake exe progress write`. Keep hand-written README edits outside those markers.
- **Resolving merge conflicts.** If two branches conflict in `docs/progress/*` or inside the README progress markers, merge the source and inventory changes first, then regenerate once with `nix develop .#interop -c lake exe progress write`. When reconciling concurrent edits to `standards/inventory/<id>.json`, merge by stable requirement ID so every obligation is retained once.
- **Git visibility for Nix.** Nix flakes read only Git-tracked paths. Stage newly created files (`git add` or `git add -N <path>`) before running `nix develop` or `nix flake check`.

## Language and bilingual (`.ja.md`) policy

- **Canonical English.** Lean identifiers, module names, inventory keys and normative specifications use English as their canonical anchor.
- **Mandatory `.ja.md` pairs.** Every hand-written human-facing Markdown file MUST maintain synchronized English (`*.md`) and Japanese (`*.ja.md`) versions at merge time. CI checks that both files exist. Reviewers check that their meanings agree. The only single-language files are auto-generated reports (`docs/progress/*.md`), legal files ([`LICENSE`](LICENSE), [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md)), and agent or GitHub reserved files (`AGENTS.md`, `.github/*`).
- **Issue/PR language and help for non-Japanese speakers.** You are welcome to write Issues, Discussions and Pull Requests in either **English or Japanese**. If you do not write Japanese, you may attach an AI-assisted draft `.ja.md` translation or check "Translation help requested from maintainer" in the PR template, and a maintainer will help finalize the Japanese version before merge.

## AI-assisted contributions

Using AI coding, proof and translation tools is welcome, and noting significant AI assistance in the PR checklist is encouraged. However, **human contributors retain full responsibility** for every submitted change:

1. **Source fidelity and residual holes.** Personally read the pinned specification clauses and check the [five residual audit holes](policy/trust.md#residual-audit-holes-what-mechanical-checks-do-not-close)—verifying that `Spec` definitions, `Decide` bridges, adapter projections and inventory entries capture the prose without dropping edge cases or weakening requirements.
2. **Rights and provenance.** Verify that no third-party specification prose, grammar or test corpus with incompatible terms was copied without review, attribution and updates to `rights` and [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md).
3. **Review accountability.** Be prepared to explain your design choices, types and proof assumptions during code review, and never let automated agents post to external upstream repositories without explicit human authorization.

## Review and verification

1. **Read the source.** Check the edition, clause and strength of each requirement. For example, [JSON](docs/json/README.md) recommends unique names and receivers can differ in how they handle duplicates.
2. **Read the theorem type.** Identify hypotheses and excluded inputs. Look for implementation-independent contracts such as [Ping](examples/JsonRpc/Ping.lean).
3. **Trace the executable and adapter.** Locate the exact function from the `↔` theorem, and check JSON adapters, external I/O, compilation and runtime behavior separately.

Inspect a definition, theorem type and axiom dependencies from the repository root:

```sh
lake build JsonSchemaDecide
lake env lean --stdin <<'LEAN'
import JsonSchemaDecide
#print JsonSchema.Schema.Satisfies
#check JsonSchema.Schema.validate_iff
#print axioms JsonSchema.Schema.validate_iff
LEAN
```

- `lake test -- spec` audits [`Weblib.lean`](Weblib.lean) and each `Spec` module. They may import `Spec`, bundled `Init`, `Std` and `Lean` modules, and external modules [reviewed for `spec`](policy/lean.json).
- `lake test -- proofs` adds `Decide/`, [`WeblibDecide.lean`](WeblibDecide.lean) and audited sample targets (`JsonRpcServer`, `Greeting`) to the [audit](tools/AuditAll.lean), and checks all `examples/` except the optional Mathlib connection.

Both commands [audit transitive axiom dependencies](tools/WeblibAudit.lean), allowing only `propext`, `Classical.choice` and `Quot.sound`. Lean's kernel checks proofs and `↔` extension equality relative to definitions; reviewers judge how faithfully those definitions capture the source text.

## Check a local checkout

Run these commands at the repository root. The first two need only Lean 4.37.1. The Nix commands target Linux. See [Interop](Interop/README.md) for external tools and datasets.

| Goal | Command |
| --- | --- |
| Check specifications and theorems | `lake test -- spec` |
| Also check decision procedures and examples except the optional Mathlib bridge | `lake test -- proofs` |
| Check package sources, pins and reviews with Lean | `lake exe policy` |
| Check Markdown relative links, anchors and `.ja.md` pairs | `lake exe docs` |
| Lint local inventory structure and notice anchors | `lake exe progress lint` |
| Enter the development shell with Lean, curl and XMLStarlet | `nix develop` |
| Enter a shell for specifications alone | `nix develop .#spec` |
| Run all external comparisons | `nix develop .#interop -c lake test -- interop` |
| Run one suite, for example URI | `nix develop .#uri -c lake test -- Uri` |
| Regenerate README coverage blocks and `docs/progress/` | `nix develop .#interop -c lake exe progress write` |
| Run everything from an isolated specification build to interop | `nix flake check` |

<details>
<summary>Updating Lean in the development environment</summary>

Update [`lean-toolchain`](lean-toolchain) and the `lean-nixpkgs` revision in [`flake.nix`](flake.nix) together. Run `nix flake lock`, enter the new development shell and run `lake clean` once before checking the build.

</details>

## Contribution terms

Unless explicitly stated otherwise, original contributions intentionally submitted for inclusion in Weblib are licensed under [Apache License 2.0, section 5](LICENSE). Check your authority to contribute and flag different terms before submission.

When copying or adapting grammars, examples or test data, [review the source terms](policy/trust.md#source-material-and-third-party-rights). Record the source, revision, location, modifications and required notices, and update the relevant [inventory](policy/coverage.md) and [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md).
