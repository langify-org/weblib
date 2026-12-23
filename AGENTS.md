# AGENTS.md — Agent Guide for Weblib

Weblib is a Lean 4 library of formal specifications, proofs, reference implementations and differential tests for Web standards. Treat [`CONTRIBUTING.md`](CONTRIBUTING.md) and [`policy/README.md`](policy/README.md) as the single source of truth; do not invent local exceptions to normative policies.

## Canonical documents

- Contribution tracks & Definitions of Done: [`CONTRIBUTING.md`](CONTRIBUTING.md) ([日本語](CONTRIBUTING.ja.md))
- Normative policies: [Index](policy/README.md) · [Trust & layers](policy/trust.md) · [Lean 4 style](policy/lean-style.md) · [Scope](policy/scope.md) · [Coverage](policy/coverage.md) · [Interop](policy/interop.md) · [Lean pins](policy/lean.json) · [Interop peers](policy/peers.json)
- Guides & living records: [Docs map](docs/README.md) · [Design principles](docs/principles.md) · [Reuse review](docs/records/reuse.md) · [Upstream candidates](docs/records/upstream.md)

## Core value & anti-Goodhart rules

1. **Specifications over proof counts.** Weblib's primary value is faithful, composable formalization of standards prose in `Spec/`—not the count of mechanically proved `*_iff` lemmas. `Impl/` and conformance proofs exist to bridge `Spec/` to differential testing against real external peers.
2. **Anchor every `Spec` rule to protocol carriers.** Every declaration cited by an inventory (`spec`, `function`, `contract`, `proof`, `candidate`, `divergences`) must belong to the document's declared `modules` or transitive `uses`, and `Spec` definitions must constrain real protocol carriers rather than encoding prose as disconnected boolean-flag formulas (`(a b : Bool) → Prop`). Classify host UI, operational or administrative prose with rule-level `exclude` and a clear reason instead of inventing tautological flag predicates.
3. **Preserve standard-permitted discretion in `Spec`.** Where a clause leaves recipient recovery, ordering or extensions open, keep `Spec` permissive for every conforming implementation and fix a concrete profile only in `Impl/`.
4. **Only reviewed external peers earn `Interop` credit; keep peer APIs active and generators unbiased.** Only third-party implementations registered in [`policy/peers.json`](policy/peers.json) count toward `Interop` ratios or the `Interop Tested` stage; in-repository `model` scripts earn zero `Interop` credit. Pick one active, idiomatic peer API per capability (never pair a deprecated or buggy legacy API with a modern API via regex routing in adapter glue). Write few unbiased domain generators rather than peer-tailored `kind` lanes—gate narrower peer contracts on one explicit structural condition—and test actual structural branches in observation predicates rather than generator tags or hard-coded templates.
5. **Keep differential PBT pure agreement; isolate divergences as minimal reproducers.** Generated PBT runs must check agreement (`Weblib == Peer`) on each peer's applicable domain; never generate random batches to reverse-assert that a peer fails or exhibits a bug. When an external peer disagrees, never weaken `Spec` or filter the input out of the generator. Verify the source clause, isolate the discrepancy as a fixed minimal 1-line reproducer (earning zero generated PBT hits), record a 6-field `divergences` entry (`peer`, `section`, `kind` in `"bug"`/`"contract"`, `input`, `theorem`, `note`) surfaced in `docs/progress/<id>.md`, and document it in `Interop/README(.ja).md`; if the clause is genuinely ambiguous, surface the options for human review.

## Repository map: standards work vs. audit TCB

Weblib separates **ordinary standards work** from its **governance and audit TCB (meta-layer)** so agents never weaken the referee to pass a check:

### Ordinary standards plane (clause, implementation & suite PRs)

- `Spec/` & [`Weblib.lean`](Weblib.lean) — Implementation-independent specifications and theorems (`Weblib.lean` imports `Spec` only).
- `Impl/` — Reference implementations and conformance proofs (register new libraries in [`lakefile.toml`](lakefile.toml) and [`tools/AuditAll.lean`](tools/AuditAll.lean)).
- `Interop/<Subject>/` — Per-subject differential PBT and external test suites (`check.sh` and `peer.nix`; see [`Interop/README.md`](Interop/README.md)).
- `examples/` — Public API and boundary examples checked by `lake test -- proofs` (`examples/Mathlib/` is isolated).
- `standards/` & `docs/` — Target catalogs, per-edition inventories (`standards/inventory/<id>.json`), guides and reuse/upstream records.
- [`policy/lean.json`](policy/lean.json), [`policy/peers.json`](policy/peers.json) & [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md) — Reviewed external dependency/peer registries and legal notices updated when a standards PR adds a peer or package.
- `docs/progress/` & `<!-- progress:start -->`…`<!-- progress:end -->` in `README(.ja).md` — **Auto-generated** by `lake exe progress write`; never hand-edit.

### Governance & audit TCB (meta-layer — dedicated PRs only)

- `policy/*.md` (`*.ja.md`), `AGENTS.md`, `CONTRIBUTING(.ja).md`, `GOVERNANCE(.ja).md`, `SECURITY(.ja).md`, `CODE_OF_CONDUCT(.ja).md` & `.github/` — Normative rules, contributor governance, CI workflows and PR templates.
- `tools/` (except registering an `Impl` import in `tools/AuditAll.lean`), `flake.nix`, `flake.lock`, `Interop/default.nix`, `Interop/observations.mjs` & `Interop/WeblibInterop.lean` — Axiom/import auditor ([`WeblibAudit.lean`](tools/WeblibAudit.lean)), policy/docs/coverage verifiers and sandbox harnesses.

## Non-negotiable invariants

1. **Zero `sorry` or extra axioms.** Only `propext`, `Classical.choice` and `Quot.sound` are permitted transitively. Never disguise unproved assumptions as tests.
2. **TCB immutability during standards tasks.** Never modify the governance & audit TCB (`policy/*.md`, `tools/`, `flake.nix`, `Interop/default.nix`, `Interop/observations.mjs`, `AGENTS.md`, `.github/`) to make a standards task pass. Propose rule or verifier changes only in standalone meta PRs with explicit human direction.
3. **Layer isolation.** `Spec` must build and pass `lake test -- spec` with `Impl`, `examples` and `Interop` removed. `Impl` must never import `Interop` or `examples`.
4. **Denominator integrity.** Account for every heading of the pinned edition. Never create placeholder inventories/stubs for `Not Started` targets, and never delete or merge uncovered obligations to inflate coverage ratios.
5. **Source rights.** `Apache-2.0` applies only to original work. Verify publisher terms before copying grammars, excerpts or fixtures, and update `rights` and [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md).
6. **No unauthorized external posts.** Obtain explicit human permission before opening issues, PRs or comments on upstream or third-party repositories.

## Verification commands

Use `nix develop` for repository tools and `nix develop .#interop` for all external comparisons. A single suite such as Uri has its own shell (`nix develop .#uri`). Run `bash tools/run-lean.sh tools/Policy.lean` before loading a changed Lake configuration.

```sh
lake test -- spec                                    # Audit Spec/ and Weblib.lean imports & axioms
lake test -- proofs                                  # Audit Spec/ + Impl/ + Greeting and check examples/
lake exe policy                                      # Verify lakefile.toml, lake-manifest.json & policy/lean.json
lake exe docs                                        # Verify Markdown relative links, anchors & .ja.md pairs
lake lean tools/Tests/Policy.lean                     # Dependency and import/axiom regression tests
lake lean tools/Tests/Docs.lean                      # Markdown regression tests
lake lean tools/Tests/Progress.lean                  # Inventory, evidence and report regression tests
lake exe progress lint                               # Validate inventory schemas, outlines & notice anchors
lake exe progress dependents rfc5234                 # Replace rfc5234 with the changed document ID
lake exe progress verify                             # Verify pinned source SHA-256 hashes, headings & excerpts online
nix develop .#interop -c lake exe progress write     # Run proofs + interop and regenerate READMEs & docs/progress/
nix flake check -L --no-update-lock-file             # Sandboxed checks on Linux. Online verification is separate.
```

## Practical gotchas

- **Track new paths for Nix.** Run `git add -N <new-files>` (or stage them) before `nix develop` or `nix flake check`; untracked files are invisible to Nix flakes.
- **README markers.** Keep hand-written edits in `README.md` and `README.ja.md` strictly outside `<!-- progress:start -->` and `<!-- progress:end -->`. Resolve conflicts in generated files by re-running `progress write`.
- **Atomic Lake pins.** Update [`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json) and [`policy/lean.json`](policy/lean.json) together; `WeblibAudit.lean` rejects both ungranted imports and unused grants.
- **Visibility vs. evidence.** `WeblibAudit.lean` audits `private` declarations for axioms but omits `private` names from `WEBLIB_EVIDENCE`; every declaration cited in `standards/inventory/<id>.json` (`spec`, `function`, `contract`, `proof`, `candidate`, `divergences`) must be public and live in the document's `modules` or transitive `uses`.
- **Peer registry.** Update [`policy/peers.json`](policy/peers.json) and `Interop/<Subject>/peer.nix` together when adding an external `implementation` peer; `lake exe progress check` rejects both unreviewed peer IDs and unused suite grants.
- **Shared rules.** Use `dependents` above, inspect imports and test a distinguishing input through each affected public API and edition.
- **Mandatory bilingual docs.** Every hand-written Markdown doc (except `AGENTS.md`, `THIRD_PARTY_NOTICES.md`, `docs/progress/*.md` and `.github/*`) must update `*.md` and `*.ja.md` together.

## Pull request readiness

Use the [PR template](.github/pull_request_template.md). Keep PR descriptions concise—omit routine proof counts and command logs that CI already checks. For ordinary standards PRs, highlight only applicable review points (`Spec` fidelity & preserved discretion, `exclude` & denominators, `peers.json` & `divergences`, rights & `lean.json`); for standalone meta / TCB PRs, explain the rule or audit change directly in plain prose. The contributor remains responsible for source fidelity, rights and theorem assumptions.
