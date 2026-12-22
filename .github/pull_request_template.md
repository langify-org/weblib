<!-- You may write this PR in English or Japanese. / PR の説明は英語・日本語どちらで記述しても構いません。 -->
<!-- Keep only relevant prompts. See CONTRIBUTING.md / CONTRIBUTING.ja.md and policy/README.md / policy/README.ja.md. -->

## Change and scope / 変更内容と対象範囲

<!-- Describe the behavior or clause, its pinned edition and any change to coverage denominators. -->
<!-- For partial documents, name reviewed sections and pending headings. Identify pinned dependencies and any source excerpts checked by verify. -->
<!-- For target changes, explain the shared rule, source edition, selection rationale, new vs. reused IDs and collection memberships (see policy/scope.md). -->

## Reuse and trust / 再利用・依存・権利関係

<!-- See policy/trust.md (policy/trust.ja.md) and docs/records/reuse.md. -->

- Existing definitions checked, reuse decision and a distinguishing example:
- Dependency changes (`lakefile.toml`, `lake-manifest.json`, `policy/lean.json`), licenses, affected layers and rollback:
- Source terms, adapted material and required notices (`rights` in inventory, `THIRD_PARTY_NOTICES.md`):
- General results worth sharing upstream (`docs/records/upstream.md` / `upstream.ja.md`):

## Verification / 検証結果

<!-- Give commands and results. Separate proved statements and assumptions from observed test cases. -->
<!-- Note affected consumers (`python3 tools/progress dependents <id>`), peer sources (`implementation` vs. `model`), edition differences, skips and remaining gaps. -->

## Checklist / チェックリスト

- [ ] No `sorry`, unapproved axioms or layer boundary violations (`lake test -- spec` / `lake test -- proofs`)
- [ ] Coverage denominators preserved (every dropped, split or excluded requirement is justified above)
- [ ] Hand-written documentation edits include synchronized `*.md` and `*.ja.md` pairs (or `[ ] Translation help requested from maintainer`)
- [ ] If AI tools assisted this contribution: I personally verified fidelity to the pinned source text, third-party rights/notices, and all theorem assumptions (AI usage notes, if any: )
