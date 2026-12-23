<!-- Write in English or Japanese. Omit bullets that do not apply; CI already checks axioms, layers, kernel ↔ shapes, links and reports. -->

## Motivation & summary / 背景と変更概要

## Review focus (residual audit holes) / レビューの焦点（残存する監査境界）

<!-- For ordinary standards PRs (Spec / Decide / Interop / standards), note only what applies: -->
- **`Spec` fidelity, granularity & discretion:** <!-- Core protocol types, clause-to-spec granularity, preserved discretion (`MAY`/nondeterminism tightness), theorem hypotheses -->
- **Harness projections & generators (`Interop`):** <!-- What `*Suite.lean` / `compare.mjs` compares or omits, generator boundary coverage -->
- **`exclude` & denominators:** <!-- Any excluded prose items, `gap`/`internal` reasons or denominator changes -->
- **`peers.json` & `divergences`:** <!-- External peers used, `"bug"` vs `"contract"` rulings with minimal `input` and `Spec` theorems -->
- **Rights & `lean.json`:** <!-- Source/fixture licenses (`THIRD_PARTY_NOTICES.md`) or Lake dependency pins -->
<!-- For meta / TCB PRs (`policy/*.md`, `tools/`, `flake.nix`, `AGENTS.md`, `.github/`), delete the bullets above and explain the rule or audit change in plain prose. -->

- [ ] Verified against the pinned source text, residual audit holes and third-party rights (including AI-assisted changes) / 原典条文・残存する穴・権利関係を確認済み
- [ ] Translation help requested from maintainer / メンテナに翻訳支援を希望
