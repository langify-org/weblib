# Normative policies

[Weblib](../README.md) · [日本語](README.ja.md) · [Contributing](../CONTRIBUTING.md) · [Documentation](../docs/README.md)

This directory contains Weblib's **normative engineering policies**—the invariants that specifications, proofs, implementations, inventories and external comparisons MUST satisfy.

Following IETF and W3C conventions, Weblib separates its documentation into three layers:

| Layer | Location | Role |
| --- | --- | --- |
| **Normative policies** | `policy/` | Mandatory rules (`MUST`, `MUST NOT`), strong defaults (`SHOULD`) and permitted options (`MAY`), plus reviewed dependency and peer registries in [`lean.json`](lean.json) and [`peers.json`](peers.json) |
| **Informative guides** | [`docs/`](../docs/README.md) (excluding `records/` and `progress/`), [`Interop/README.md`](../Interop/README.md), [`examples/README.md`](../examples/README.md) | Design rationale, porting tutorials, standard-by-standard walkthroughs and command recipes |
| **Living records and data** | [`docs/records/`](../docs/records/reuse.md), `standards/`, `docs/progress/` | Point-in-time reuse and upstream logs, machine-readable target catalogs and inventories, and generated coverage reports |

When an informative guide or comment appears to conflict with a document in `policy/`, the normative policy governs.

## Policy index

| Policy | Governs |
| --- | --- |
| [Architecture, dependencies and trust](trust.md) | Four-layer import isolation, transitive axiom auditing, shared-rule impact checks, stateful protocol assumptions, Lake dependency pinning, third-party rights and upstream contributions |
| [Lean 4 coding, API and naming conventions](lean-style.md) | Module layout and target registration, naming patterns, source-citing docstrings, non-lossy type design, public API compatibility and `private` declarations |
| [Target selection policy](scope.md) | Which Web standards belong in Weblib, how editions are chosen and what a target listing means |
| [Inventory and coverage rules](coverage.md) | Section classification, denominator integrity, `Spec` / `Impl` / `Interop` evidence rules, structured `divergences`, `Excluded` summary deltas, source pinning and report generation |
| [External comparisons and differential PBT](interop.md) | `Interop/<Subject>/check.sh` runner contract and `peer.nix` dependencies, exit codes, active peer API selection, unbiased generators, pure-agreement differential PBT, minimal divergence reproducers, deterministic seeds and shrinking, peer attribution (`implementation` vs. `model`) and boundary documentation |
| [Reviewed Lake packages (`lean.json`)](lean.json) | Machine-checked allowlist of external Lean repositories, full commit hashes, unpacked source hashes and layer-specific direct imports |
| [Reviewed Interop peers (`peers.json`)](peers.json) | Machine-checked allowlist of external comparison implementations, Nix pin files and per-suite attribution grants |

## Two planes: ordinary standards work vs. audit TCB

To avoid infinite meta-rule regress, Weblib divides repository changes into two planes:

| Plane | Repository paths | Change rule |
| --- | --- | --- |
| **Ordinary standards work** | `Spec/`, `Weblib.lean`, `Impl/`, `Interop/<Subject>/`, `examples/`, `standards/`, `docs/`, [`THIRD_PARTY_NOTICES.md`](../THIRD_PARTY_NOTICES.md), [`lakefile.toml`](../lakefile.toml), [`tools/AuditAll.lean`](../tools/AuditAll.lean) (target imports) and reviewed registry entries in [`lean.json`](lean.json) / [`peers.json`](peers.json) | Governed mechanically by the verifiers below and reviewed via the condensed semantic focal points (`Spec` fidelity & discretion, `exclude`, `peers.json` / `divergences`, rights) |
| **Governance & audit TCB (meta-layer)** | `policy/*.md` (`*.ja.md`), `tools/` (verifier logic), [`flake.nix`](../flake.nix), `flake.lock`, [`Interop/default.nix`](../Interop/default.nix), [`Interop/observations.mjs`](../Interop/observations.mjs), [`Interop/WeblibInterop.lean`](../Interop/WeblibInterop.lean), [`AGENTS.md`](../AGENTS.md), `CONTRIBUTING(.ja).md`, `GOVERNANCE(.ja).md`, `SECURITY(.ja).md`, `CODE_OF_CONDUCT(.ja).md` and `.github/` | **Immutable during standards tasks**—never edit the referee to make a clause PR pass. Propose TCB changes only in standalone meta PRs explained directly in plain prose |

## Canonical language and bilingual maintenance

1. **Canonical specification language.** Lean identifiers, module names, inventory keys and the normative meaning of project policies are anchored in English.
2. **Mandatory bilingual pairs.** Every hand-written human-facing Markdown document MUST maintain synchronized English (`*.md`) and Japanese (`*.ja.md`) versions. Only auto-generated reports (`docs/progress/*.md`), legal notices ([`LICENSE`](../LICENSE), [`THIRD_PARTY_NOTICES.md`](../THIRD_PARTY_NOTICES.md)), and tool or GitHub reserved files ([`AGENTS.md`](../AGENTS.md), `.github/*`) are single-language.

## Mechanical checks vs. human review

CI enforces structural, cryptographic and kernel-level invariants, while human reviewers judge semantic fidelity to the source standard and legal permissions. Passing CI is necessary, never sufficient, for merging.

| Concern | Enforced mechanically in CI | Verified by human reviewers |
| --- | --- | --- |
| **Layer boundaries & axioms** | [`WeblibAudit.lean`](../tools/WeblibAudit.lean) checks `.olean` origins, direct layer imports, unused import grants, `sorry`-freedom and transitive axioms (`propext`, `Classical.choice`, `Quot.sound` only); [`flake.nix`](../flake.nix) builds `Spec` with `Impl`, `examples` and `Interop` removed | That definitions are not weakened or circular, and that stateful, concurrent, timing or cryptographic assumptions are stated explicitly |
| **External Lean dependencies** | [`tools/Policy.lean`](../tools/Policy.lean) verifies [`lakefile.toml`](../lakefile.toml), [`lake-manifest.json`](../lake-manifest.json) and [`lean.json`](lean.json) offline; Nix fetches unpacked sources by SHA-256 with commit-qualified store names | Maintainer health, license compatibility, build cost, narrow import scope, hypothesis compatibility and exit plan |
| **Source editions & inventories** | [`lake exe progress`](../tools/Progress/) verifies source SHA-256 pins, complete heading outlines, excerpt blocks, `THIRD_PARTY_NOTICES.md` anchors, public Lean declaration references scoped to declared `modules` and transitive `uses`, theorem `typeRefs` (`function` + `contract`), fresh report generation and CI step summary `Excluded` count deltas alongside denominators | That `Spec` definitions faithfully model the source prose over real protocol carriers without dummy flags or weakened discretion, that rule-level `exclude` items contain no protocol semantics, and that every normative clause is captured without hiding gaps |
| **Differential PBT & interop** | [`WeblibTest.lean`](../tools/WeblibTest.lean) and `lake exe progress check` run all suites under a fixed seed (`20261221`), reject skips or mismatches, verify [`peers.json`](peers.json) grants and unused grants, credit `Interop` solely to reviewed external implementations, validate 6-field `divergences` entries (`peer`, `section`, `kind` in `"bug"`/`"contract"`, `input`, `theorem`, `note`), and surface them as primary review tables in `docs/progress/<id>.md` (folding raw hit counts under `<details>` in [`comparisons.md`](../docs/progress/comparisons.md)) | Whether peers in `peers.json` use active, idiomatic APIs (without legacy regex glue), whether generators remain unbiased and check pure agreement on real structural branches rather than reverse-asserting peer bugs, and whether `divergences` kinds (`"bug"` vs. `"contract"`) and rulings accurately reflect the source text |
| **Rights & attribution** | `lake exe progress lint` requires `rights.terms`, `rights.use` and valid notice anchors for every inventory; Lake packages `LICENSE` and `THIRD_PARTY_NOTICES.md` | Publisher terms per edition (e.g., IETF Trust Legal Provisions for code components vs. prose), authority to copy excerpts or test corpora, and required attribution wording |
| **Documentation & localization** | CI checks relative Markdown links, report freshness and mandatory `.ja.md` file pairs | Clarity, accuracy of Japanese and English prose, and consistency between docstrings, guides and normative rules |
