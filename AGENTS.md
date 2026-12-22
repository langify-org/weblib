# AGENTS.md — Agent Guide for Weblib

Weblib is a Lean 4 library of formal specifications, proofs, reference implementations and differential tests for Web standards. Treat [`CONTRIBUTING.md`](CONTRIBUTING.md) and [`policy/README.md`](policy/README.md) as the single source of truth; do not invent local exceptions to normative policies.

## Canonical documents

- Contribution tracks & Definitions of Done: [`CONTRIBUTING.md`](CONTRIBUTING.md) ([日本語](CONTRIBUTING.ja.md))
- Normative policies: [Index](policy/README.md) · [Trust & layers](policy/trust.md) · [Lean 4 style](policy/lean-style.md) · [Scope](policy/scope.md) · [Coverage](policy/coverage.md) · [Interop](policy/interop.md) · [Lean pins](policy/lean.json) · [Interop peers](policy/peers.json)
- Guides & living records: [Docs map](docs/README.md) · [Design principles](docs/principles.md) · [Reuse review](docs/records/reuse.md) · [Upstream candidates](docs/records/upstream.md)

## Core value & anti-Goodhart rules

1. **Specifications over proof counts.** Weblib's primary value is faithful, composable formalization of standards prose in `Spec/`—not the count of mechanically proved `*_iff` lemmas. `Impl/` and conformance proofs exist to bridge `Spec/` to differential testing against real external peers.
2. **Anchor every `Spec` rule to protocol carriers.** Every inventory with `Spec` evidence declares `roots` (core protocol types or entry judgments). Cited `Spec` definitions must connect to `roots` (or `uses` roots) in the non-theorem definition graph, and unanchored boolean-flag predicates (`(a b : Bool) → Prop`) are rejected. Classify host UI, operational or administrative prose with rule-level `exclude` and a clear reason instead of inventing disconnected flag formulas.
3. **Preserve standard-permitted discretion in `Spec`.** Where a clause leaves recipient recovery, ordering or extensions open, keep `Spec` permissive for every conforming implementation and fix a concrete profile only in `Impl/`.
4. **Only reviewed external peers earn `Interop` credit.** Only third-party implementations registered in [`policy/peers.json`](policy/peers.json) count toward `Interop` ratios or the `Interop Tested` stage; in-repository `model` scripts earn zero `Interop` credit. Never hard-code generator templates into comparison scripts or count literal fixture checks as generated PBT hits.
5. **Treat peer mismatches as high-value findings.** When an external peer disagrees, never weaken `Spec` or narrow the generator to hide the input. Compare the source clause, `Spec` and peer behavior: if the peer deviates from the standard, record a `divergences` entry backed by an audited `Spec` theorem and document it in `Interop/README(.ja).md`; if the clause is genuinely ambiguous, surface the options for human review.

## Repository map

- `Spec/` & [`Weblib.lean`](Weblib.lean) — Implementation-independent specifications and theorems (`Weblib.lean` imports `Spec` only).
- `Impl/` — Reference implementations and conformance proofs (register new libraries in [`lakefile.toml`](lakefile.toml) and [`tools/AuditAll.lean`](tools/AuditAll.lean)).
- `Interop/` — Differential PBT and external test suites (`Interop/<Subject>/check.sh` and `peer.nix`; see [`Interop/README.md`](Interop/README.md)).
- `examples/` — Public API and boundary examples checked by `lake test -- proofs` (`examples/Mathlib/` is isolated).
- `standards/` — Machine-readable target catalogs (`catalog.json`, `selected.json`, `collections.json`) and per-edition inventories (`standards/inventory/<id>.json`).
- `docs/progress/` & `<!-- progress:start -->`…`<!-- progress:end -->` in `README(.ja).md` — **Auto-generated** by `lake exe progress write`; never hand-edit.
- `tools/` — Axiom/import auditor ([`WeblibAudit.lean`](tools/WeblibAudit.lean)), Lean tools for dependencies (`Policy.lean`), Markdown (`Docs.lean`) and coverage (`Progress/`), with tests in `tools/Tests/`.

## Non-negotiable invariants

1. **Zero `sorry` or extra axioms.** Only `propext`, `Classical.choice` and `Quot.sound` are permitted transitively. Never disguise unproved assumptions as tests.
2. **Layer isolation.** `Spec` must build and pass `lake test -- spec` with `Impl`, `examples` and `Interop` removed. `Impl` must never import `Interop` or `examples`.
3. **Denominator integrity.** Account for every heading of the pinned edition. Never create placeholder inventories/stubs for `Not Started` targets, and never delete or merge uncovered obligations to inflate coverage ratios.
4. **Source rights.** `Apache-2.0` applies only to original work. Verify publisher terms before copying grammars, excerpts or fixtures, and update `rights` and [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md).
5. **No unauthorized external posts.** Obtain explicit human permission before opening issues, PRs or comments on upstream or third-party repositories.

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
- **Visibility vs. evidence.** `WeblibAudit.lean` audits `private` declarations for axioms but omits `private` names from `WEBLIB_EVIDENCE`; every declaration cited in `standards/inventory/<id>.json` (`roots`, `spec`, `function`, `contract`, `proof`, `candidate`, `divergences`) must be public.
- **Peer registry.** Update [`policy/peers.json`](policy/peers.json) and `Interop/<Subject>/peer.nix` together when adding an external `implementation` peer; `lake exe progress check` rejects both unreviewed peer IDs and unused suite grants.
- **Shared rules.** Use `dependents` above, inspect imports and test a distinguishing input through each affected public API and edition.
- **Mandatory bilingual docs.** Every hand-written Markdown doc (except `AGENTS.md`, `THIRD_PARTY_NOTICES.md`, `docs/progress/*.md` and `.github/*`) must update `*.md` and `*.ja.md` together.

## Pull request readiness

Use the [PR template](.github/pull_request_template.md). Omit routine proof counts and command-output logs that CI already checks; focus on the condensed human-review surfaces: (1) protocol `roots`, preserved discretion and theorem hypotheses, (2) rule-level `exclude` choices and denominator changes, (3) reviewed peers ([`policy/peers.json`](policy/peers.json)), peer `divergences` rulings with `Spec` witness theorems and reasons for any uncredited `model`-only checks, and (4) third-party rights and [`policy/lean.json`](policy/lean.json) pins. AI disclosure is encouraged. The contributor remains responsible for source fidelity, rights and theorem assumptions.
