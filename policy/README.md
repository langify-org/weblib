# Normative policies

[Weblib](../README.md) · [日本語](README.ja.md) · [Contributing](../CONTRIBUTING.md) · [Documentation](../docs/README.md)

This directory contains Weblib's **normative engineering policies** governing specifications (`Spec/`), kernel-checked decision procedures (`Decide/`), inventories (`standards/`) and external comparisons (`Interop/`).

Following IETF and W3C conventions, Weblib separates its documentation into three layers:

| Layer | Location | Role |
| --- | --- | --- |
| **Normative policies** | `policy/` | Soundness invariants, structural heuristics, residual audit boundaries, and reviewed dependency and peer registries in [`lean.json`](lean.json) and [`peers.json`](peers.json) |
| **Informative guides** | [`docs/`](../docs/README.md) (excluding `records/` and `progress/`), [`Interop/README.md`](../Interop/README.md), [`examples/README.md`](../examples/README.md) | Design rationale, porting tutorials, standard-by-standard walkthroughs and command recipes |
| **Living records and data** | [`docs/records/`](../docs/records/reuse.md), `standards/`, `docs/progress/` | Point-in-time reuse and upstream logs, machine-readable target catalogs and inventories, and generated coverage reports |

When an informative guide or comment appears to conflict with a document in `policy/`, the normative policy governs.

## Epistemic status of rules

To prevent contributors and AI agents from either over-trusting mechanical checks or contorting specifications to satisfy organizational templates, Weblib distinguishes three epistemic categories across all policies:

| Category | Meaning | How contributors and AI agents apply it |
| --- | --- | --- |
| **`[Soundness Invariant]`** | Mechanically enforced by Lean's kernel or a TCB verifier; passing logically entails a stated formal property—and nothing outside its stated boundary | **Mandatory without exception.** Read both what the check proves and what it *does not* prove |
| **`[Structural Heuristic]`** | Organizational principle that keeps `Spec/`, `Decide/` and `Interop/` readable and auditable; **not** a logical proof of correctness | Follow by default so reviewers can spot defects easily, never treat compliance as proof of semantic correctness, and **never distort `Spec`** if a standard's genuine structure requires a different shape—explain the reason and ask for human review |
| **`[Residual Audit Hole]`** | Irreducible semantic boundary that survives all mechanical checks and heuristics | Inspect explicitly against the pinned source prose and adapter code during authoring and PR review |

## Policy index

| Policy | Governs |
| --- | --- |
| [Architecture, dependencies and trust](trust.md) | `Spec/` · `Decide/` · `Interop/` · `examples/` layer isolation, transitive axiom auditing, kernel `↔` verification, the five residual audit holes, Lake dependency pinning, third-party rights and upstream contributions |
| [Lean 4 coding, API and naming conventions](lean-style.md) | Module layout and target registration, naming patterns, source-citing docstrings, non-lossy type design, preserving discretion in `Spec/`, public API compatibility and `private` declarations |
| [Target selection policy](scope.md) | Which Web standards belong in Weblib, how editions are chosen and what a target listing means |
| [Inventory and coverage rules](coverage.md) | Section classification, denominator integrity, `Spec` and `Interop` ratios, kernel-checked `decisions` (`↔`), structured `divergences`, `Excluded` summary deltas, source pinning and report generation |
| [External comparisons and differential PBT](interop.md) | `Interop/<Subject>/check.sh` runner contract and `peer.nix` dependencies, exit codes, active peer API selection, unbiased generators, pure-agreement differential PBT, minimal divergence reproducers, deterministic seeds and shrinking, peer attribution (`implementation` vs. `model`) and residual comparison holes |
| [Reviewed Lake packages (`lean.json`)](lean.json) | Machine-checked allowlist of external Lean repositories, full commit hashes, unpacked source hashes and layer-specific (`spec` / `decide`) direct imports |
| [Reviewed Interop peers (`peers.json`)](peers.json) | Machine-checked allowlist of external comparison implementations, Nix pin files and per-suite attribution grants |

## Two planes: ordinary standards work vs. audit TCB

To avoid infinite meta-rule regress, Weblib divides repository changes into two planes:

| Plane | Repository paths | Change rule |
| --- | --- | --- |
| **Ordinary standards work** | `Spec/`, `Weblib.lean`, `Decide/`, `WeblibDecide.lean`, `Interop/<Subject>/`, `examples/`, `standards/`, `docs/`, [`THIRD_PARTY_NOTICES.md`](../THIRD_PARTY_NOTICES.md), [`lakefile.toml`](../lakefile.toml), [`tools/AuditAll.lean`](../tools/AuditAll.lean) (target imports) and reviewed registry entries in [`lean.json`](lean.json) / [`peers.json`](peers.json) | Governed mechanically by the verifiers below and reviewed against the residual semantic holes (`Spec` fidelity & discretion, harness projections, `exclude`, `peers.json` / `divergences`, rights) |
| **Governance & audit TCB (meta-layer)** | `policy/*.md` (`*.ja.md`), `tools/` (verifier logic), [`flake.nix`](../flake.nix), `flake.lock`, [`Interop/default.nix`](../Interop/default.nix), [`Interop/observations.mjs`](../Interop/observations.mjs), [`Interop/WeblibInterop.lean`](../Interop/WeblibInterop.lean), [`AGENTS.md`](../AGENTS.md), `CONTRIBUTING(.ja).md`, `GOVERNANCE(.ja).md`, `SECURITY(.ja).md`, `CODE_OF_CONDUCT(.ja).md` and `.github/` | **Immutable during standards tasks**—never edit the referee to make a clause PR pass. Propose TCB changes only in standalone meta PRs explained directly in plain prose |

## Canonical language and bilingual maintenance

1. **Canonical specification language.** Lean identifiers, module names, inventory keys and the normative meaning of project policies are anchored in English.
2. **Mandatory bilingual pairs.** Every hand-written human-facing Markdown document MUST maintain synchronized English (`*.md`) and Japanese (`*.ja.md`) versions. Only auto-generated reports (`docs/progress/*.md`), legal notices ([`LICENSE`](../LICENSE), [`THIRD_PARTY_NOTICES.md`](../THIRD_PARTY_NOTICES.md)), and tool or GitHub reserved files ([`AGENTS.md`](../AGENTS.md), `.github/*`) are single-language.

## Mechanical checks vs. human review

CI enforces structural, cryptographic and kernel-level `[Soundness Invariants]`, while human reviewers judge the `[Residual Audit Holes]`—semantic fidelity to the source standard, adapter/generator honesty and legal permissions. Passing CI is necessary, never sufficient, for merging.

| Concern | Enforced mechanically in CI (`[Soundness Invariant]`) | Verified by human reviewers (`[Residual Audit Hole]`) |
| --- | --- | --- |
| **Layer boundaries & axioms** | [`WeblibAudit.lean`](../tools/WeblibAudit.lean) checks `.olean` origins, direct layer imports, unused import grants, `sorry`-freedom and transitive axioms (`propext`, `Classical.choice`, `Quot.sound` only); [`flake.nix`](../flake.nix) builds `Spec` with `Decide`, `examples` and `Interop` removed | That definitions are not weakened or circular, and that stateful, concurrent, timing or cryptographic assumptions are stated explicitly |
| **Decision equivalence (`↔`)** | `WeblibAudit.lean` and [`Evidence.lean`](../tools/Progress/Evidence.lean) verify at the Lean kernel `Expr` level that every `decisions` entry concludes `LHS ↔ RHS` with no vacuous or disconnected `Prop` premise, separating the `Decide` function from a pure-`Spec` contract (surfacing any dependent certificate premise in `docs/progress/<id>.md`), and require audited `decisions` whenever `Decide` modules or `Interop` credits exist | Whether `Interop` JSON adapters or `compare.mjs` lose fields behind `Decide`, whether `decisions` exercise the full requirement rather than a narrow sub-predicate, and whether nondeterministic relations are constrained against over-permissiveness |
| **External Lean dependencies** | [`tools/Policy.lean`](../tools/Policy.lean) verifies [`lakefile.toml`](../lakefile.toml), [`lake-manifest.json`](../lake-manifest.json) and [`lean.json`](lean.json) offline; Nix fetches unpacked sources by SHA-256 with commit-qualified store names | Maintainer health, license compatibility, build cost, narrow import scope, hypothesis compatibility and exit plan |
| **Source editions & inventories** | [`lake exe progress`](../tools/Progress/) verifies source SHA-256 pins, complete heading outlines, excerpt blocks, `THIRD_PARTY_NOTICES.md` anchors, public Lean declaration references scoped to declared `modules` and transitive `uses`, fresh report generation and CI step summary deltas (`Excluded`, `Spec`, `Interop`, `Peers / bugs / contracts`) | That `Spec` definitions faithfully model the source prose over real protocol carriers without dummy flags or suppressed discretion, that rule-level `exclude` items contain no protocol semantics, and that every normative clause is captured without hiding gaps |
| **Differential PBT & interop** | [`WeblibTest.lean`](../tools/WeblibTest.lean) and `lake exe progress check` run all suites under a fixed seed (`20261221`), reject skips or mismatches, verify [`peers.json`](peers.json) grants and unused grants, credit `Interop` solely to reviewed external implementations, validate 6-field `divergences` entries (`peer`, `section`, `kind` in `"bug"`/`"contract"`, `input`, `theorem`, `note`), and surface them in `docs/progress/<id>.md` and `README(.ja).md` | Whether peers use active, idiomatic APIs (without legacy regex glue), whether generators cover boundary inputs without peer-tailored filtering or reverse-asserting peer bugs, and whether `divergences` kinds (`"bug"` vs. `"contract"`) and rulings accurately reflect the source text |
| **Rights & attribution** | `lake exe progress lint` requires `rights.terms`, `rights.use` and valid notice anchors for every inventory; Lake packages `LICENSE` and `THIRD_PARTY_NOTICES.md` | Publisher terms per edition (e.g., IETF Trust Legal Provisions for code components vs. prose), authority to copy excerpts or test corpora, and required attribution wording |
| **Documentation & localization** | CI checks relative Markdown links, report freshness and mandatory `.ja.md` file pairs | Clarity, accuracy of Japanese and English prose, and consistency between docstrings, guides and normative rules |
