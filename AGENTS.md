# AGENTS.md — Agent Guide for Weblib

Weblib is a Lean 4 library of formal specifications, theorems, kernel-checked decision procedures (`↔`) and differential peer comparisons for Web standards. Treat [`CONTRIBUTING.md`](CONTRIBUTING.md) and [`policy/README.md`](policy/README.md) as the single source of truth; do not invent silent local exceptions.

## Canonical documents

- Contribution tracks & Definitions of Done: [`CONTRIBUTING.md`](CONTRIBUTING.md) ([日本語](CONTRIBUTING.ja.md))
- Normative policies: [Index](policy/README.md) · [Trust & layers](policy/trust.md) · [Lean 4 style](policy/lean-style.md) · [Scope](policy/scope.md) · [Coverage](policy/coverage.md) · [Interop](policy/interop.md) · [Lean pins](policy/lean.json) · [Interop peers](policy/peers.json)
- Guides & living records: [Docs map](docs/README.md) · [Design principles](docs/principles.md) · [Reuse review](docs/records/reuse.md) · [Upstream candidates](docs/records/upstream.md)

## Epistemic taxonomy of rules (read this first)

AI agents frequently fail either by mistaking organizational heuristics for mathematical proofs of correctness (Goodharting the checklist while leaving semantic holes) or by contorting a formal specification to obey a structural heuristic literally when a standard genuinely requires a different shape. Every rule in Weblib belongs to one of three distinct epistemic categories:

1. **`[Soundness Invariant]` (mechanically guaranteed — zero exceptions, bounded scope):** Enforced by Lean's kernel or a TCB verifier. Passing the check logically entails a specific formal property—and nothing beyond its stated boundary:
   - **Axioms & layer isolation ([`WeblibAudit.lean`](tools/WeblibAudit.lean), `checks.spec`):** Proves zero `sorry`, transitive axioms within `{propext, Classical.choice, Quot.sound}`, reviewed imports only, and standalone compilability of `Spec/` with `Decide/`, `examples/` and `Interop/` deleted. *Does not prove* that `Spec/` matches the English standard or is non-vacuous.
   - **Kernel `↔` equivalence of `Decide/` ([`WeblibAudit.lean`](tools/WeblibAudit.lean), [`Evidence.lean`](tools/Progress/Evidence.lean)):** Every entry `(function, spec, iff)` in an inventory's `decisions` table is inspected at the Lean kernel `Expr` level: `iff` must conclude `LHS ↔ RHS` with no vacuous (`False`) or unreferenced `Prop` premise, isolating `function` on one side (without `spec`) and `spec` on the other side using pure `Spec/` constants (zero `Decide/` constants; any dependent certificate premise is surfaced verbatim in `docs/progress/<id>.md`). This prevents a stronger one-way implementation (`Impl ⊊ Spec`) from passing peer tests while masking an under-constrained `Spec`. *Does not prove* that external JSON adapters or JS scripts preserve every field of `function`'s output.
   - **Source, denominator & peer pins ([`Progress`](tools/Progress/)):** Proves pinned source SHA-256 and complete heading outlines, keeps whole-document ratios at `?` while any section is `pending`, requires explicit reasons for `exclude` (reporting `Excluded` count deltas in CI), credits `Interop` solely to reviewed external peers in [`policy/peers.json`](policy/peers.json) backed by audited `↔` `decisions` (in-repository `model` scripts earn `0%`), and requires audited `Spec/` theorems on 6-field `divergences`.
2. **`[Structural Heuristic]` (auditability & cognitive clarity — not a correctness proof):** Organizational principles designed so humans and AI agents can read specifications and spot discrepancies without clutter:
   - Keep `Spec/` focused on readable protocol types, declarative `Prop` relations and theorems; place computable decision procedures and `*_iff` bridges in `Decide/` without premature runtime optimizations (such as duplicate `TreeMap` caches), and put opinionated sample applications that pick one concrete profile (such as a sequential JSON-RPC server) in `examples/`.
   - Anchor `Spec` definitions to real protocol carriers rather than disconnected boolean-flag formulas (`(a b : Bool) → Prop`); classify host UI, operational or administrative prose with `exclude` and a clear reason.
   - Preserve standard-permitted discretion (`MAY`, unspecified recovery, batch permutations) in `Spec/`.
   - Pick one active, idiomatic peer API per capability (never pair a deprecated or buggy legacy API with a modern API via regex routing in adapter glue). Write few unbiased domain generators (gating narrower peer contracts on one explicit structural condition rather than proliferating peer-tailored `kind` lanes), keep differential PBT pure agreement (`Weblib == Peer`), and isolate peer disagreements into fixed minimal 1-line reproducers (earning zero PBT hits) recorded in `divergences`.
   - *How to apply heuristics:* Obeying them never proves semantic correctness—you must still audit the residual holes below. Conversely, if a standard's genuine structure makes a heuristic unnatural, **never distort `Spec`** to force-fit the template; document the reason and ask for human review.
3. **`[Residual Audit Hole]` (irreducible semantic risks — mandatory review checklist):** Even when every `[Soundness Invariant]` and `[Structural Heuristic]` is satisfied, five holes remain outside mechanical verification and must be audited directly against the source prose and harness code:
   1. **Harness & projection loss (`Decide/` → `Interop/<Subject>/*.lean` / `compare.mjs`):** Dropping fields or applying lossy normalization (`norm(weblib) == norm(peer)`) outside Lean hides `Spec` defects in the discarded data.
   2. **Clause-to-`spec` granularity mismatch:** A requirement demanding conditions A, B and C can appear covered+tested if `decisions` and `pbt` only exercise sub-predicate A while B or C is weak or omitted.
   3. **Generator blind spots:** Because `Spec` and `Decide` are linked by `↔`, a shared misreading on an unsampled boundary (such as `NUL` octets, `obs-text` or calendar boundaries) will pass PBT undetected.
   4. **Over-permissiveness on nondeterministic relations:** Functional evaluators (`eval x = y ↔ C x y`) pin down a unique output per input, whereas checking positive peer outputs against a binary relation (`check x (peer x) == true`) only tests `Peer ⊆ Spec` and would pass even `Spec x y := True`. Constrain discretionary clauses via functional invariant projections or negative/uniqueness theorems in `Spec/`.
   5. **Unobservable clauses & shared single-peer misreadings:** Clauses with no external peer API (`Interop < 100%` is expected and honest) or single-peer consensus bugs rely entirely on direct prose review.

## Repository map: standards work vs. audit TCB

Weblib separates **ordinary standards work** from its **governance and audit TCB (meta-layer)** so agents never weaken the referee to pass a check:

### Ordinary standards plane (clause, decision & suite PRs)

- `Spec/` & [`Weblib.lean`](Weblib.lean) — Implementation-independent specifications and theorems (`Weblib.lean` imports `Spec` only).
- `Decide/` & [`WeblibDecide.lean`](WeblibDecide.lean) — Kernel-checked `↔` decision procedures for `#eval` and `Interop` (register new libraries in [`lakefile.toml`](lakefile.toml), [`WeblibDecide.lean`](WeblibDecide.lean) and [`tools/AuditAll.lean`](tools/AuditAll.lean)).
- `Interop/<Subject>/` — Per-subject differential PBT and external test suites (`check.sh` and `peer.nix`; see [`Interop/README.md`](Interop/README.md)).
- `examples/` — Sample applications (such as `JsonRpcServer`, `Store`, `Greeting`) and public API boundary tests checked by `lake test -- proofs` (`examples/Mathlib/` is isolated).
- `standards/` & `docs/` — Target catalogs, per-edition inventories (`standards/inventory/<id>.json`), guides and reuse/upstream records.
- [`policy/lean.json`](policy/lean.json), [`policy/peers.json`](policy/peers.json) & [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md) — Reviewed external dependency/peer registries and legal notices updated when a standards PR adds a peer or package.
- `docs/progress/` & `<!-- progress:start -->`…`<!-- progress:end -->` in `README(.ja).md` — **Auto-generated** by `lake exe progress write`; never hand-edit.

### Governance & audit TCB (meta-layer — dedicated PRs only)

- `policy/*.md` (`*.ja.md`), `AGENTS.md`, `CONTRIBUTING(.ja).md`, `GOVERNANCE(.ja).md`, `SECURITY(.ja).md`, `CODE_OF_CONDUCT(.ja).md` & `.github/` — Normative rules, contributor governance, CI workflows and PR templates.
- `tools/` (except registering a target import in `tools/AuditAll.lean`), `flake.nix`, `flake.lock`, `Interop/default.nix`, `Interop/observations.mjs` & `Interop/WeblibInterop.lean` — Axiom/import/`↔` auditor ([`WeblibAudit.lean`](tools/WeblibAudit.lean)), policy/docs/coverage verifiers and sandbox harnesses.

## Non-negotiable invariants

1. **Zero `sorry` or extra axioms.** Only `propext`, `Classical.choice` and `Quot.sound` are permitted transitively. Never disguise unproved assumptions as tests.
2. **TCB immutability during standards tasks.** Never modify the governance & audit TCB (`policy/*.md`, `tools/`, `flake.nix`, `Interop/default.nix`, `Interop/observations.mjs`, `AGENTS.md`, `.github/`) to make a standards task pass. Propose rule or verifier changes only in standalone meta PRs with explicit human direction.
3. **Layer isolation & `↔` bridges.** `Spec` must build and pass `lake test -- spec` with `Decide`, `examples` and `Interop` removed. `Decide` must never import `Interop` or `examples`, and every `decisions` entry must satisfy the kernel `↔` check.
4. **Denominator integrity.** Account for every heading of the pinned edition. Never create placeholder inventories/stubs for `Not Started` targets, and never delete or merge uncovered obligations to inflate coverage ratios.
5. **Source rights.** `Apache-2.0` applies only to original work. Verify publisher terms before copying grammars, excerpts or fixtures, and update `rights` and [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md).
6. **No unauthorized external posts.** Obtain explicit human permission before opening issues, PRs or comments on upstream or third-party repositories.

## Verification commands

Use `nix develop` for repository tools and `nix develop .#interop` for all external comparisons. A single suite such as Uri has its own shell (`nix develop .#uri`). Run `bash tools/run-lean.sh tools/Policy.lean` before loading a changed Lake configuration.

```sh
lake test -- spec                                    # Audit Spec/ and Weblib.lean imports & axioms
lake test -- proofs                                  # Audit Spec/ + Decide/ + audited examples and compile examples/
lake exe policy                                      # Verify lakefile.toml, lake-manifest.json & policy/lean.json
lake exe docs                                        # Verify Markdown relative links, anchors & .ja.md pairs
lake lean tools/Tests/Policy.lean                    # Dependency and import/axiom regression tests
lake lean tools/Tests/Docs.lean                      # Markdown regression tests
lake lean tools/Tests/Progress.lean                  # Inventory, kernel ↔ evidence and report regression tests
lake exe progress lint                               # Validate inventory schemas, outlines & notice anchors
lake exe progress dependents rfc5234                 # Replace rfc5234 with the changed document ID
nix develop .#interop -c lake test -- interop        # Run all external peer comparisons
nix develop .#interop -c lake exe progress check     # Check proofs, interop & report freshness without writing
nix develop .#interop -c lake exe progress write     # Regenerate README progress blocks & docs/progress/*
nix flake check -L --no-update-lock-file             # Full sandboxed CI gate (spec, policy, interop, progress, docs)
```

Before opening or updating a PR:

- Stage new files (`git add` or `git add -N <path>`) before running `nix` commands, since Nix flakes only see Git-tracked paths.
- Update English (`*.md`) and Japanese (`*.ja.md`) hand-written Markdown pairs in lockstep (except `AGENTS.md`, `LICENSE`, `THIRD_PARTY_NOTICES.md`, `.github/*` and generated `docs/progress/*.md`).
- Run `nix flake check -L --no-update-lock-file` (and `lake exe progress verify` when source pins or `excerpts` changed).
