# Weblib policies

[Weblib](../README.md) · [日本語](README.ja.md) · [Contributing](../CONTRIBUTING.md) · [Guides](../docs/README.md)

Use the policies below to prepare and review a change. **MUST** marks a requirement, **SHOULD** a recommendation and **MAY** an option. Read the normative language of each source standard according to its own edition.

| If you are changing… | Read |
| --- | --- |
| A target, edition or collection | [Scope and selection](scope.md) and [list updates](coverage.md#refresh-milestones) |
| A layer boundary, import, dependency or third-party material | [Trust, reuse, rights and upstream contributions](trust.md) |
| A Lean module, definition, theorem or public API | [Lean style and compatibility](lean-style.md) |
| A requirement, operation, source pin or reported fraction | [Inventories and coverage](coverage.md) |
| A comparison, generator or observed condition | [Interop and differential property tests](interop.md) |

## What CI checks and what reviewers check

The [workflow](../.github/workflows/progress.yml) runs the [Nix checks](../flake.nix) and verifies sources online. A passing check establishes only the facts in its column.

| Change | Automated checks | Human review |
| --- | --- | --- |
| Targets and inventories | [Inventory checks](../tools/progress/inventory.py) validate IDs, memberships, outline hashes and references | Confirm the reusable rule, chosen edition, completeness of the outline, pending sections and changes in distinct documents and denominators |
| Sources and rights | `python3 tools/progress verify` compares hashes, headings and recorded excerpts. Inventory checks require terms, use and valid notice references when supplied | Read the original, assess interpretation and permissions, and check that all required notices are present |
| Dependencies | [Package checks](../tools/policy/check.py) compare Lake configuration, lock and [reviews](lean.json). Nix checks fetched sources against pins | Review provenance, licenses, build scripts, transitive changes, alternatives and rollback |
| Lean and APIs | `lake test -- spec` builds and audits Spec in isolation in Nix. `lake test -- proofs` adds Impl and Greeting to the audit and checks examples except the optional Mathlib bridge | Check layer design, public compatibility, names, documentation, source fidelity, theorem hypotheses and what the executable actually calls |
| Evidence and reports | The [audit](../tools/WeblibAudit.lean) checks import permissions and axiom dependencies. The [progress tool](../tools/progress/) checks declarations, theorem type references and generated files | Read the contract and theorem separately. Verify that every claimed operation and condition matches the requirement, including failure cases |
| Comparisons | The [runner](../tools/WeblibTest.lean) runs suites. Progress requires successful suites and checks observation counts and peer labels | Check independence, edition differences, boundaries, known limitations, exclusions and replay |

In the [PR](../.github/pull_request_template.md), explain the scope, reuse decisions, changed assumptions, verification results, skips and remaining gaps. Report changes to coverage denominators even when the displayed percentage stays the same.

## Where records live

- [Reuse decisions](../docs/records/reuse.md) and [upstream candidates](../docs/records/upstream.md) record what was tried, when and why. [lean.json](lean.json) lists the currently reviewed packages.
- [Standards data](../standards/) holds the catalog, selections, collections and per-document JSON inventories. [Progress reports](../docs/progress/) and the marked sections of both READMEs are generated. [Regenerate them](coverage.md#check-and-update) after integrating changes.
