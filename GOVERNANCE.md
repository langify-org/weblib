# Project Governance

[Weblib](README.md) · [日本語](GOVERNANCE.ja.md) · [Contributing](CONTRIBUTING.md) · [Normative policies](policy/README.md) · [Code of Conduct](CODE_OF_CONDUCT.md)

Weblib uses a lightweight, transparent **Maintainer-led** governance model designed around the central requirement of a formal standards library: every merged claim must remain faithful to its pinned specification and auditable across downstream proofs.

## Roles

- **Contributors** — Anyone who proposes targets, reports counterexamples or specification discrepancies, formalizes clauses, proves reference implementations, improves tooling or reviews pull requests.
- **Reviewers** — Contributors with demonstrated expertise in specific Web standards, Lean 4 proof engineering or differential testing who are invited to review pull requests in those areas.
- **Maintainers** — Responsible for architectural coherence, dependency and trust reviews ([`policy/lean.json`](policy/lean.json)), source rights verification, release stability and final merge decisions. Current lead maintainer: `@shin-sakata` (see [`.github/CODEOWNERS`](.github/CODEOWNERS)).

As external contributors build a sustained record of accurate clause formalizations and constructive reviews, maintainers invite them to become area Reviewers and Maintainers.

## Decision-making by change category

Different kinds of changes carry different levels of proof, compatibility and supply-chain risk:

| Change category | Governing policy | Review and approval rules |
| --- | --- | --- |
| **Clause formalization, reference implementation or Interop suite** | [`policy/lean-style.md`](policy/lean-style.md), [`policy/coverage.md`](policy/coverage.md), [`policy/interop.md`](policy/interop.md) | Standard PR review checking clause fidelity against the pinned edition, theorem direction and hypotheses, denominator integrity, `nix flake check` pass and bilingual `.ja.md` sync when docs change |
| **Target list or collection update** (`standards/selected.json`, `collections.json`, `catalog.json`) | [`policy/scope.md`](policy/scope.md), [`policy/coverage.md#refresh-milestones`](policy/coverage.md#refresh-milestones) | Must state the shared proof question, pinned edition, two cases the rule distinguishes, and changes in distinct vs. reused document IDs. Can be approved before any Lean code or inventory exists |
| **External Lake dependency addition, upgrade or removal** (`lakefile.toml`, `lake-manifest.json`, `policy/lean.json`) | [`policy/trust.md`](policy/trust.md) | Requires explicit maintainer sign-off on provenance, license, transitive dependency footprint, build cost, narrow layer grants (`spec` vs. `impl`) and exit plan. Adding an entry to `lean.json` in a PR never self-approves trust |
| **Breaking public API or shared-rule semantic change** | [`policy/trust.md`](policy/trust.md), [`policy/lean-style.md`](policy/lean-style.md) | Requires `python3 tools/progress dependents <id>` analysis, migration of all in-repository consumers, a distinguishing regression case in `examples/` and explicit rationale in the PR description |
| **Normative policy or audit tool change** (`policy/`, `tools/WeblibAudit.lean`, `tools/policy/`) | [`policy/README.md`](policy/README.md) | A maintainer reviews the intent and impact. When a check changes behavior, update tests for both accepted and rejected cases |

## Resolving specification interpretation disputes

When contributors or implementations disagree on what a standard requires:

1. **Return to the pinned edition and official errata.** The normative text of the pinned edition—read together with its cited RFC 2119 / RFC 8174 modality rules and published errata—takes precedence over folklore or vendor habits.
2. **Produce a minimal distinguishing input.** Frame the question around concrete inputs where the two readings diverge, and check what differential peers in `Interop/` produce.
3. **Never let implementation bugs dictate `Spec`.** Existing implementations help surface edge cases, but their behavior alone never settles normative meaning. When a third-party peer violates unambiguous specification text, preserve the reproducer and document the peer limitation rather than weakening `Spec`.
4. **Model genuine ambiguity explicitly.** When a specification genuinely leaves a choice open or underspecified, capture that freedom explicitly in `Spec` (for example via relational non-determinism, permutations or an explicit receiver profile parameter) rather than arbitrarily hardcoding one choice as the sole valid behavior.
5. **Maintainer tie-break.** If technical consensus cannot be reached after reviewing the text and counterexamples, the maintainer records the decision, its clause rationale and any remaining assumptions in the PR and module docstrings.
