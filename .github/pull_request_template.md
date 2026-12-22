<!-- Write in English or Japanese. Omit subsections that do not apply. CI checks mechanical invariants (axioms, layers, links, reports); focus here on the semantic and legal judgments that require human review. -->
<!-- 英語・日本語のどちらでも書けます。該当しない項目は省略してください。公理・層分離・リンク・レポート一致などの機械的不変条件は CI が検査するため、人間が判断すべき意味的・法的な論点をここに記載してください（ルーチンな証明件数やコマンド実行ログの列挙は不要です）。 -->

## 1. Protocol roots & Spec fidelity / プロトコル中核型（`roots`）と原典への忠実性

- **Pinned edition, clauses & purpose / 固定した原典の版・対象節・目的:** <!-- For target changes, distinguish new document IDs from reused IDs. / 対象追加では新規文書 ID と既存 ID の再利用を区別してください。 -->
- **Core carriers & `roots` / 中核キャリア型と `roots`:** <!-- Confirm core types preserve source distinctions without artificial flag fields, and note key positive/negative cases. / 原典の区別を潰さず不自然なフラグも混入していないこと、主要な正例・反例を記載してください。 -->
- **Preserved discretion & hypotheses / 原典の裁量と定理の仮定:** <!-- What `MAY` or unspecified behavior is kept open in `Spec` vs. fixed in `Impl`, plus stateful/environmental hypotheses. / `Spec` で許容した未規定・裁量範囲と `Impl` で固定した選択、および状態・環境に関する仮定を記載してください。 -->

## 2. Inventory boundaries & exclusions / インベントリの境界・除外（`exclude`）・分母

- **Exclusions (`exclude`) / スコープ外分類（`exclude`）:** <!-- List any section- or rule-level `exclude` items and why they carry no protocol semantics. / 節または要件単位の `exclude` 一覧と、プロトコル意味論を含まない理由を記載してください。 -->
- **Gaps & denominator changes / 残る `gap`・`internal` と分母の変化:** <!-- Explain any partial `gap`, `internal` reason, or split/merged/removed requirements. / 部分対応の `gap`、`internal` の理由、要件の分割・統合等による分母の変化理由を記載してください。 -->

## 3. External peers & divergences / 外部比較相手（`peers.json`）と不一致の裁定（`divergences`）

- **Reviewed peers (`policy/peers.json`) & observation boundary / 審査済み外部比較相手と観測境界:** <!-- Name the third-party peers and what is inside/outside the differential test boundary. / 比較した第三者実装と、差分 PBT の観測範囲・除外境界を記載してください。 -->
- **Peer divergences (`divergences`) / 外部実装との不一致と原典裁定:** <!-- Cite the governing clause, `Spec` witness theorem and peer behavior for each divergence. / 外部実装と結果が分かれた箇所について、根拠条文・`Spec` 証拠定理・相手側の挙動と裁定理由を記載してください。 -->
- **Uncredited `model`-only checks / `model` のみの箇所（ある場合）:** <!-- Explain why no mature external peer covers those conditions. / 既存の外部実装を使えずリポジトリ内 `model`（`Interop` 非計上）とした箇所があれば理由を記載してください。 -->

## 4. Rights, dependencies & reuse / 権利関係・外部依存（`lean.json`）・再利用

- **Source & fixture rights / 原典・テストデータの権利と出典表示:** <!-- Publisher terms, copied/adapted grammars or corpora, `rights` metadata and `THIRD_PARTY_NOTICES.md`. / 発行元の条件、転載・改変箇所、`rights` と `THIRD_PARTY_NOTICES.md` の更新内容。 -->
- **Dependencies & reuse / 依存（`policy/lean.json`）・再利用・上流還元:** <!-- Reviewed Lake pins, reuse comparisons (`docs/records/reuse.md`) and upstream candidates (`docs/records/upstream.md`). / 外部 Lean 依存、既存定義との比較判断、上流への還元候補。 -->

## Human review checklist / 人間による確認チェックリスト

- [ ] I read the pinned source clauses and verified `Spec` fidelity, `roots`, hypotheses and `exclude` boundaries (including AI-assisted changes) / AI 支援箇所を含め、固定原典の条文を自ら読み、`Spec` の忠実性・`roots`・定理の仮定・`exclude` 境界を確認済み
- [ ] External peer selection (`policy/peers.json`), `divergences` rulings and third-party rights/notices are verified / 外部比較相手の選定（`policy/peers.json`）・不一致の裁定（`divergences`）・権利表示を確認済み
- [ ] English (`*.md`) and Japanese (`*.ja.md`) documentation are synchronized / 日英の文書（`*.md` と `*.ja.md`）を同期済み
- [ ] Translation help requested from maintainer / メンテナに翻訳支援を希望

AI assistance (optional) / AI 利用の補足（任意）:
