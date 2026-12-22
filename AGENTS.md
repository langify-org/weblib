# Working on Weblib

Start with [Contributing](CONTRIBUTING.md), [normative policies](policy/README.md), [coverage rules](policy/coverage.md) and the relevant [report](docs/progress/targets.md). Japanese versions of the [contribution guide](CONTRIBUTING.ja.md) and [coverage rules](policy/coverage.ja.md) are available.

## Changes to the target list

- Follow the [selection policy](policy/scope.md) ([日本語](policy/scope.ja.md)). Explain the reusable rule, source edition and change in **distinct** document count. Check existing IDs before adding sources.
- Put additional sources in `standards/selected.json` and curated memberships in `standards/collections.json`. Refer to indexed documents by ID. Only run `refresh` for a deliberate index update. Follow the [regeneration steps](policy/coverage.md#refresh-milestones) even for a target-only change.
- A listed target can remain unstarted. Do not create placeholder inventories, claims or tests to signal adoption.

## Reuse and review

- Before implementing, read the [dependency, upstream and trust policy](policy/trust.md) ([日本語](policy/trust.ja.md)) and [Lean 4 coding conventions](policy/lean-style.md) ([日本語](policy/lean-style.ja.md)). Check the [reuse review](docs/records/reuse.md), Weblib, the bundled libraries and relevant Lean projects. Compare hypotheses and at least one input that distinguishes the representations. Reuse matching results or explain the gap.
- When a shared rule changes, run `python3 tools/progress dependents <id>` to find inventory consumers. Check public imports and a distinguishing case through each affected API. Review changes to the meaning of a requirement even if its ID or count is unchanged.
- Track reused inventories in `uses`. For a normative dependency without an inventory, pin the target and cited headings in `sourceRefs`. Record exact source fixtures under `excerpts` where supported. Review source terms, exercise both sides of each boundary and run `python3 tools/progress verify`. References and fixed examples earn no coverage by themselves.
- Spec may import reviewed external modules. Keep it independent of Impl, examples and Interop. For a package change update the Lake configuration, lock and [reviews](policy/lean.json) together. Check all transitive changes and run `python3 tools/policy/check.py` before building. Keep package choices and new imports narrow.
- Record source terms and use in each inventory's `rights` field. Check the edition before copying grammar, examples or fixtures. Preserve required notices in source and [third-party notices](THIRD_PARTY_NOTICES.md). Only Weblib's original work carries the [project license](LICENSE).
- After proving a reusable result, check upstream sources and open proposals. Record viable [upstream candidates](docs/records/upstream.md) with consumers and next steps. Get explicit authorization before submitting externally.
- Use the [PR prompts](.github/pull_request_template.md) for handoff. Include relevant reuse decisions, changes to trust assumptions, verification results and remaining gaps.

## One assignment

1. Pick one edition and a set of sections or stable requirement IDs. Check the pinned original and the outstanding work in `standards/inventory/<id>.json`. Search for reusable results with `python3 tools/progress find <id>` or a fully qualified declaration name.
2. Account for every heading of the pinned edition. Preserve untouched sections and open requirements. Use `pendingSections` for unclassified headings. For partial work, publish fractions only for named `scopes` whose sections are classified. Keep whole-document fractions unknown while any headings are pending. Never infer completion from an import, a successful build or the number of passing examples.
3. Add implementation-independent definitions and theorems to `Spec`. Keep public imports compatible. Use `Impl` for a reference implementation and prove its conformance. Cite the contract and function in the theorem type. Record unproved work as a candidate. Do not introduce `sorry`, new axioms or unverified assumptions disguised as tests.
4. Add external comparisons under `Interop/<subject>/check.sh`. Document peers, versions, observation boundaries, seed and replay. Keep published examples separate from generated inputs. A mismatch must fail with a reproducible counterexample. Explain any excluded behavior.
   Group observations by the source of each expected result. Name existing implementations and independent models separately. Exercise edition-specific differences and document known peer limitations with a reproducer and the source clause.
5. Update the document inventory with the exact scope, Lean names, operations and observed conditions. Check the source and the theorem statement separately. Mention changes to denominators and remaining gaps in the handoff.

## Parallel changes

- Give each worker an independent worktree. Assign disjoint files or sections. Agree on shared definitions before duplicating them. Keep unrelated files and other workers’ changes intact.
- Keep ordinary clause work out of the global catalog. Refresh it only for an explicit change to targets. Reconcile inventory conflicts by stable ID, retaining each obligation once.
- Each worker can run `python3 tools/progress lint` and the relevant Lean and Interop checks. The integrating worker regenerates both READMEs and `docs/progress/` once from the combined tree. Resolve generated conflicts by regeneration. Keep hand-written README text outside the markers.
- For a standalone change, do the integration steps yourself. Run `nix develop -c python3 tools/progress write`, then `nix flake check -L`. New paths must be visible to the Git flake. Run `python3 tools/progress verify` for source changes. Report failures, skips and the exact scope of any checks not run.
