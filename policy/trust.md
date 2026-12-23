# Architecture, dependencies and trust

[Normative policies](README.md) · [日本語](trust.ja.md) · [Lean 4 style](lean-style.md) · [Reuse review](../docs/records/reuse.md) · [Upstream candidates](../docs/records/upstream.md) · [Reviewed packages](lean.json)

Weblib builds on existing Lean definitions and proofs while keeping formal specifications readable and auditable in isolation. Instead of maintaining an unconstrained "reference implementation" layer that could be stronger than `Spec` and mask loose specifications during peer testing, Weblib separates pure specifications (`Spec/`) from kernel-checked `↔` decision procedures (`Decide/`), differential peer comparisons (`Interop/`) and concrete sample applications (`examples/`). **Spec can use Mathlib, CSLib and other reviewed libraries.** Each review covers a repository, a commit, its purpose and the exact modules that Weblib imports directly.

## Layer boundaries and axiom rules

| Layer | Allowed direct imports | Epistemic role |
| --- | --- | --- |
| `Spec/` and [`Weblib.lean`](../Weblib.lean) | `Spec`, bundled `Init`, `Std` and `Lean` modules, and external modules reviewed for `spec` in [`lean.json`](lean.json) | Pure protocol types, declarative `Prop` relations and theorems (plus standard-defined syntactic codecs) |
| `Decide/` and [`WeblibDecide.lean`](../WeblibDecide.lean) | `Spec`, `Decide`, bundled modules, and external modules reviewed for `decide` in [`lean.json`](lean.json) | Executable decision procedures for `#eval` and `Interop`, tied to `Spec` by kernel-checked `↔` theorems |
| `examples/` and `tools/` | Relevant layers and reviewed dependencies. Repository checks and reporting are implemented in Lean | Sample applications (which may choose one concrete profile refining `Spec`) and audit/progress verifiers |
| `Interop/` | Each suite pins its external runtimes and datasets through `Interop/<Subject>/peer.nix` and documents them under [`Interop/`](../Interop/README.md) | Differential PBT and published-corpus checks comparing Weblib against independent external peers |

- **`[Soundness Invariant]` Strict layer isolation.** `Spec` MUST remain independently buildable and auditable with `Decide`, `examples` and `Interop` deleted from the checkout (`nix flake check` verifies this in `checks.spec`). `Decide` MUST NOT import comparison harnesses, examples or test tools, and declarations in `examples/` are excluded from the `WEBLIB_EVIDENCE` coverage index. Re-exporting modules to bypass these boundaries is forbidden.
- **`[Soundness Invariant]` No `sorry` or unapproved axioms.** Audited declarations MUST NOT depend on `sorry`, `sorryAx` or custom axioms. Transitive axiom dependencies across project and external modules are restricted to `propext`, `Classical.choice` and `Quot.sound`. Never disguise an unverified assumption as a test or boolean check.
- **`[Soundness Invariant]` Kernel-checked `↔` equivalence for `Decide`.** Every entry `(function, spec, iff)` registered under `decisions` in an inventory is inspected at the Lean kernel `Expr` level by [`WeblibAudit.lean`](../tools/WeblibAudit.lean) and [`Evidence.lean`](../tools/Progress/Evidence.lean): `iff` MUST conclude `LHS ↔ RHS` with no vacuous (`False`) or disconnected `Prop` hypothesis, placing `function` on one side (without `spec`) and `spec` on the other side using only `Spec/` constants (zero `Decide/` constants). When no `Prop` binder is present (`Unconditional`), `function` and `spec` have identical extension across all inputs of their parameter types; when dependent certificate premises exist (such as `Abnf.Covered g name n`), they are surfaced verbatim in `docs/progress/<id>.md`. A one-way refinement (`function x = y → spec x y`) is rejected in `decisions`: concrete applications that pick one permitted profile belong in `examples/`.
- **`[Structural Heuristic]` Keep `Spec/` declarative and `Decide/` minimal.** Separating `Decide/` from `Spec/` is an organizational rule so readers of `Spec/` see clean specifications rather than scanner loops or termination fuel, while downstream Lean users can still import `WeblibDecide` (or `<Subject>Decide`) for `#eval`. Avoid premature runtime optimizations (such as duplicate `TreeMap` indexes) in `Decide/`—there is no standalone implementation-percentage metric to inflate.
- **`[Structural Heuristic]` Shared-rule impact checks and stateful protocol assumptions.** Whenever you change a shared specification or requirement meaning—even if requirement IDs and denominators stay unchanged—run `lake exe progress dependents <id>` to inspect direct and indirect consumers across `uses` and `sourceRefs`, check actual Lean imports, and exercise at least one distinguishing case through each affected public API (testing both editions when two editions differ). Models of stateful protocols MUST identify the actors, initial state, permitted transitions and externally observable history; proofs over sequential state MUST NOT be presented as concurrent guarantees without an explicit argument about the state store, and assumptions regarding time, transport, randomness, cryptography and threat models MUST be stated in the theorem or its docstring.

## Residual audit holes (what mechanical checks do not close)

Passing every `[Soundness Invariant]` and following every `[Structural Heuristic]` narrows the room for error, **never reduces it to zero**. Contributors, reviewers and AI agents MUST audit five irreducible boundaries directly:

1. **`[Residual Audit Hole]` Harness and projection loss (`Decide/` → `Interop/<Subject>/*.lean` / `compare.mjs`).** Kernel `↔` verification stops at the Lean `Decide` boundary. If the JSON serialization adapter in `Interop/<Subject>/*.lean` or the comparison script in `Interop/<Subject>/` compares only selected fields, pre-filters inputs, or applies a lossy normalization to both sides (`norm(weblib) == norm(peer)`), defects in the discarded fields or cases pass undetected.
2. **`[Residual Audit Hole]` Clause-to-`spec` granularity mismatch.** A single requirement in the standard's prose may impose obligations A, B and C while the `Spec` predicate connected to `decisions` and `pbt` models only A (leaving B or C weak, disconnected or omitted from the inventory).
3. **`[Residual Audit Hole]` Generator blind spots (finite sampling).** Because `Spec` and `Decide` are tied by `↔`, if both share the same misreading of a corner case (such as `NUL` octets, non-ASCII `obs-text`, empty trailing slots or leap-year boundaries) and the differential PBT generator never samples that corner, `Weblib == Peer` passes without ever testing the misread case.
4. **`[Residual Audit Hole]` Over-permissiveness on nondeterministic or discretionary relations.** Functional decision procedures (`eval x = y ↔ C x y`) determine at most one output per input, so `eval x == peer x` verifies both acceptance of `peer x` and rejection of every `y' ≠ peer x`. By contrast, when a standard permits multiple valid outputs (`MAY`, arbitrary batch permutations, unspecified error recovery) and a check only verifies `check x (peer x) == true`, positive peer runs only test `Peer ⊆ Spec` (that `Spec` is not too strict) and **cannot detect whether `Spec` is too loose** (even `Spec x y := True` would pass). Constrain discretionary clauses via functional invariant projections (such as response ID multisets) or negative/impossibility theorems in `Spec/`.
5. **`[Residual Audit Hole]` Unobservable clauses and shared single-peer misreadings.** Protocol obligations with no external library API surface legitimately receive no `Interop` credit (leaving `Interop < 100%`), and comparisons against a single peer cannot catch a misreading shared with that peer. Direct clause-by-clause review against the pinned source text remains indispensable.

## Choose a dependency

1. **Check meaning.** Pick two inputs the clause distinguishes. Can the proposed representation preserve that distinction? The URI port grammar admits `65536`, so converting to `UInt16` during parsing loses information. See [Lean 4 coding conventions](lean-style.md) and [choosing Lean types](../docs/standards/reuse.md).
2. **Look for reuse.** Check the [reuse review](../docs/records/reuse.md), Weblib and the bundled `Init`, `Std` and `Lean` libraries. Compare hypotheses and representations against relevant modules in Mathlib, CSLib, Batteries and other Lean projects on at least one distinguishing input. Reuse a matching definition, prove a bridge between representations, or document why a local definition remains necessary.
3. **Review the source and cost.** Start with `leanprover` and `leanprover-community`. For every project, examine maintainers, recent maintenance, Lean compatibility, licensing, code being introduced, transitive dependencies, build time and impact on downstream consumers. For other organizations, also document the choice and an exit plan. Defer adoption when maintenance or rights remain unclear.
4. **Limit the scope.** Import the smallest useful modules. Keep test and documentation dependencies separate from ordinary consumers. An [optional Mathlib bridge](../examples/Mathlib/Language.lean) can live in a separate environment when ordinary consumers do not need the dependency.

## Add, update or remove a Lake dependency

The build currently supports GitHub repositories with the package at the root and standard Lake build directories. Extend validation and Nix acquisition together for other layouts.

1. Review the source and any code that runs during the build. Add a `[[require]]` entry to [`lakefile.toml`](../lakefile.toml) with `name`, an HTTPS `git` URL and a full 40-digit commit in `rev`. Run `lake --keep-toolchain update <name>` from the repository root and inspect the entire [`lake-manifest.json`](../lake-manifest.json) diff.
2. Record one entry per direct and transitive dependency in [`lean.json`](lean.json). Update `lakefile.toml`, `lake-manifest.json` and `lean.json` atomically. Use the directory name (`test-dep`) even when Lake writes `«test-dep»` in the lock. Use the resolved 40-digit commit for each `rev`, even when an upstream package requested a tag or branch. Obtain the unpacked source hash below and verify the unpacked tree against the reviewed revision.
3. List fully qualified direct imports separately in `spec` and `decide`. Leave both lists empty for transitive dependencies; promote a package to a direct dependency before importing it directly. On upgrades, re-review changed hypotheses, public APIs, licenses and transitive dependencies. Remove obsolete permissions and records immediately when dropping a dependency; [`WeblibAudit.lean`](../tools/WeblibAudit.lean) rejects unused import grants.
4. Run the checks below and ask a Weblib maintainer to confirm provenance, scope and trade-offs in the PR. Adding an entry to `lean.json` yourself does not establish trust. For a rollback, revert the code, `lakefile.toml`, `lake-manifest.json` and `lean.json` together.

```sh
nix store prefetch-file --unpack --json "https://github.com/$repo/archive/$rev.tar.gz"
```

This example comes from an [isolated trial](../docs/records/reuse.md). See [`lean.json`](lean.json) for the active list.

```json
[
  {
    "name": "batteries",
    "repo": "leanprover-community/batteries",
    "rev": "18769424d1fbdc9c879be31a1c59d2f3aa5622b1",
    "hash": "sha256-RcvfaoaxNUn7035cHFZoydut+fl83Lu8GOi8XIpcieY=",
    "license": "Apache-2.0",
    "reason": "Use List.isSome_mapM in JsonText.Model.defined",
    "spec": [
      "Batteries.Data.List.Lemmas"
    ],
    "decide": []
  }
]
```

## Source material and third-party rights

[Apache-2.0](../LICENSE) covers Weblib's original work only. Distinguish independently written specifications and proofs from copied or adapted grammars, tables, excerpts and test fixtures. Check the publisher, edition and license terms for every part before copying, preserve required notices in source and distributions, and record terms and usage in the inventory's `rights` field. Defer copying material when its origin or permissions are unclear.

For example, the IETF lists [ABNF definitions](https://trustee.ietf.org/documents/trust-legal-provisions/code-components-list-3/) as code components. Check the [publication date and IETF Trust Legal Provisions](https://www.ietf-ipm.org/faq/) for each edition, as in [RFC 5234](../docs/progress/rfc5234.md) and [RFC 6901](../docs/progress/rfc6901.md). Review specification prose and non-IETF publishers' documents under their respective terms.

Recheck licenses whenever changing external test sources or pinned revisions and update [`THIRD_PARTY_NOTICES.md`](../THIRD_PARTY_NOTICES.md#external-test-data). Include [`LICENSE`](../LICENSE) and [`THIRD_PARTY_NOTICES.md`](../THIRD_PARTY_NOTICES.md) when redistributing Weblib.

## Contribute upstream

- Consider [Mathlib](https://leanprover-community.github.io/contribute/index.html) for mathematics, [CSLib](https://github.com/leanprover/cslib/blob/main/CONTRIBUTING.md) for formal languages and computer science, [Lean and Std](https://github.com/leanprover/lean4) or [Batteries](https://github.com/leanprover-community/batteries) for general data structure lemmas, and [Plausible](https://github.com/leanprover-community/plausible) for generators and shrinkers. Keep Web standard editions, clause interpretations, conformance definitions and interop decisions in Weblib.
- Check the current upstream source and open proposals before drafting a submission. Record local consumers, the generalized statement, proposed home, comparison with existing upstream lemmas and next step in [`docs/records/upstream.md`](../docs/records/upstream.md). Strip RFC-specific types from the general lemma and test a standalone proof with minimal imports and a small example.
- Before submitting externally, verify provenance, licenses, authority to contribute and the recipient project's contribution rules. **Automated agents MUST obtain explicit human authorization before opening issues, PRs or posts on external repositories.** Weblib development can proceed locally while upstream reviews a proposal.
- Link the upstream submission in [`docs/records/upstream.md`](../docs/records/upstream.md) and record the outcome. After upstream acceptance, adopt a compatible revision through the dependency review procedure above, migrate Weblib consumers and remove local duplicates. When deferring a candidate, record the trigger for revisiting it.

## Trust and verification

```sh
bash tools/run-lean.sh tools/Policy.lean
lake test -- spec
lake test -- proofs
nix flake check -L --no-update-lock-file
```

- The [package check](../tools/Policy.lean) runs before Lake loads the workspace in CI. In a trusted checkout, `lake exe policy` runs the same Lean code to compare `lakefile.toml`, `lake-manifest.json` and `policy/lean.json` offline. Run it in a checkout without local Lake overrides. Nix fetches sources by hash and supplies writable local copies to Lake only inside the sandboxed build. Each fixed-output fetch name includes the repository and full 40-digit commit so changing a revision always invalidates stale hashes. Pin CI GitHub Actions to full commit hashes and review all tool and fixture edits.
- The [Lean audit](../tools/WeblibAudit.lean) verifies that every audited local module and the audit helper resolve to `.olean` artifacts under `.lake/build/lib/lean`, enforces direct import grants per layer, rejects unused grants, collects transitive axiom dependencies across external theorems, and extracts kernel-checked `Iff` shapes for `decisions`. Because search-path checks do not validate pre-existing `.olean` contents on disk, CI MUST run clean builds.
- `lake test -- spec` audits `Spec/` and `Weblib.lean`. `lake test -- proofs` audits `Spec/`, `Weblib.lean`, `Decide/`, `WeblibDecide.lean` and the audited sample targets (`JsonRpcServer`, `Greeting`), and compiles all `examples/` except the optional Mathlib bridge ([checked separately](../docs/standards/reuse.md)). Unused external declarations, external comparison processes and build scripts lie outside the Lean kernel's axiom audit.
- Human reviewers verify the five residual audit holes above—clause fidelity, adapter projections, generator coverage, nondeterministic tightness and source rights—keeping formal proof claims separate from differential test observations under the [coverage rules](coverage.md).
