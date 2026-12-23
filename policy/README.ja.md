# 規範ポリシー体系

[Weblib](../README.ja.md) · [English](README.md) · [開発に参加する](../CONTRIBUTING.ja.md) · [ドキュメント](../docs/README.ja.md)

このディレクトリは Weblib の**規範（Normative）ポリシー**を定めます。形式仕様（`Spec/`）・カーネル検査済みの決定手続き（`Decide/`）・規格インベントリ（`standards/`）・外部照合（`Interop/`）の信頼境界と設計規約を集約しています。

IETF や W3C の文書区分にならい、Weblib はドキュメントを次の 3 層に分離しています。

| 層 | 配置場所 | 役割 |
| --- | --- | --- |
| **規範（Normative Policies）** | `policy/` | 論理的保証、構造整理則、残存する穴（監査境界）、および [`lean.json`](lean.json)・[`peers.json`](peers.json) による審査済み依存・比較相手の台帳 |
| **解説（Informative Guides）** | [`docs/`](../docs/README.ja.md)（`records/` と `progress/` を除く）、[`Interop/README.ja.md`](../Interop/README.ja.md)、[`examples/README.ja.md`](../examples/README.ja.md) | 設計の背景、条文移植のチュートリアル、規格別の解説、実行レシピ |
| **運用台帳・機械可読データ（Living Records & Data）** | [`docs/records/`](../docs/records/reuse.ja.md)、`standards/`、`docs/progress/` | 再利用・上流還元の調査記録、対象カタログとインベントリ JSON、自動生成される進捗レポート |

解説ガイドやコメントの記述が `policy/` 内の文書と食い違う場合は、本ディレクトリの規範ポリシーを優先します。

## 規則の認識論的 3 区分（AI・レビュアー共通の前提）

機械検査への過信（チェックリストだけ満たして意味論の穴を見落とす Goodhart 化）と、整理用ルールの絶対視（規格本来の構造まで不自然に歪める硬直化）の双方を防ぐため、Weblib のすべての規則は次の 3 区分のいずれかに位置づけられます。

| 区分 | 性質 | 人間・AI エージェントの適用原則 |
| --- | --- | --- |
| **`[論理的保証]`** | Lean カーネルまたは監査基盤（TCB）が機械的に強制する条件。通過すると特定の数学的性質が論理的に導かれるが、その境界の外側は一切保証しない | **例外なく必須。** 「検査通過で論理的に言えること」と「それだけでは言えないこと」の両方を正確に区別する |
| **`[構造整理則]`** | `Spec/`・`Decide/`・`Interop/` を人間と AI が読みやすく・監査しやすく保つための整理原則であり、**正しさの論理的証明ではない** | 見通し確保のため原則として従うが、遵守だけで仕様が正しいとみなしてはならない。規格自体の構造上そのまま当てはめると不自然になる場合は、**`Spec` を歪めず**理由を明記して人間の判断を仰ぐ |
| **`[残存する穴]`** | `[論理的保証]` と `[構造整理則]` をすべて満たしても原理的に残る意味論上の監査境界 | 実装時および PR レビュー時に、固定した原典条文およびハーネス実装と直接突き合わせて確認する |

## 規範ドキュメント一覧

| 文書 | 規定する範囲 |
| --- | --- |
| [アーキテクチャ・依存審査・信頼境界](trust.ja.md) | `Spec/`・`Decide/`・`Interop/`・`examples/` の層分離、推移的な公理監査、`↔` カーネル同値監査、残存する 5 つの穴、Lake 依存ピン審査、第三者の権利処理、上流への還元 |
| [Lean 4 コーディング・API・命名規約](lean-style.ja.md) | モジュール配置と登録手順、命名規則、原典を引用する docstring、情報を潰さない型設計、`Spec/` での裁量保持、公開 API 互換性と `private` 宣言の扱い |
| [対象規格の選定基準](scope.ja.md) | Weblib が扱う Web 標準の範囲、採用する版の選び方、対象登録の意味 |
| [インベントリとカバレッジ集計規約](coverage.ja.md) | 節の分類、分母の保護、`Spec` / `Interop` の集計基準、カーネル検査済み `decisions`（`↔`）、構造化 `divergences`、`Excluded` 件数差分、原典ハッシュ固定とレポート生成 |
| [外部照合・差分 PBT 規約](interop.ja.md) | `Interop/<Subject>/check.sh` の実行規約と `peer.nix` の依存関係、終了コード、現役比較 API の選定、偏りのない生成器、純粋一致の差分 PBT、最小再現例による相違分離、シード固定と反例縮小、比較元の区分（`implementation` と `model`）、外部照合の残存リスク |
| [審査済み Lake パッケージ（`lean.json`）](lean.json) | 外部 Lean リポジトリ、40 桁コミット、展開後ソースハッシュ、層別（`spec` / `decide`）の直接 import 許可リスト |
| [審査済み外部比較相手（`peers.json`）](peers.json) | 外部照合で `Interop` 計上を認める第三者実装、Nix 固定ファイル、スイート別の利用許可リスト |

## 通常作業と監査基盤（TCB）の 2 層分離

「ルールを守るためのメタ・ルール」が無限に増えるのを防ぐため、Weblib はリポジトリの変更を次の 2 層に切り分けています。

| 区分 | 対象パス | 変更の扱い |
| --- | --- | --- |
| **通常作業（Standards Plane）** | `Spec/`、`Weblib.lean`、`Decide/`、`WeblibDecide.lean`、`Interop/<Subject>/`、`examples/`、`standards/`、`docs/`、[`THIRD_PARTY_NOTICES.md`](../THIRD_PARTY_NOTICES.md)、[`lakefile.toml`](../lakefile.toml)、[`tools/AuditAll.lean`](../tools/AuditAll.lean)（対象登録）、および [`lean.json`](lean.json)・[`peers.json`](peers.json) の審査台帳エントリ | 下記の検査ツールで `[論理的保証]` を機械強制し、`[残存する穴]`（`Spec` の原典忠実性と裁量、ハーネス射影、`exclude`、`peers.json` / `divergences`、権利）を人間がレビューする |
| **規範・監査基盤（Governance & Audit TCB / メタ層）** | `policy/*.md`（`*.ja.md`）、`tools/`（検査ロジック）、[`flake.nix`](../flake.nix)、`flake.lock`、[`Interop/default.nix`](../Interop/default.nix)、[`Interop/observations.mjs`](../Interop/observations.mjs)、[`Interop/WeblibInterop.lean`](../Interop/WeblibInterop.lean)、[`AGENTS.md`](../AGENTS.md)、`CONTRIBUTING(.ja).md`、`GOVERNANCE(.ja).md`、`SECURITY(.ja).md`、`CODE_OF_CONDUCT(.ja).md`、`.github/` | **規格作業中は変更禁止**（検査を通すために審判を書き換えてはならない）。ルールや検査器自体の変更は単独のメタ PR に分離し、平易な文章で理由を説明して人間が直接判断する |

## 正本言語と日英バイリンガル維持ルール

1. **正本言語。** Lean の識別子、モジュール名、インベントリのキー、および規範ポリシーの解釈上の正本は英語とします。
2. **日英ペアの必須維持。** 人間向けの手書き Markdown 文書はすべて、英語版（`*.md`）と日本語版（`*.ja.md`）を対で維持しなければなりません（MUST）。単一言語とする例外は、自動生成レポート（`docs/progress/*.md`）、法務・権利表記（[`LICENSE`](../LICENSE)、[`THIRD_PARTY_NOTICES.md`](../THIRD_PARTY_NOTICES.md)）、およびツール・GitHub 予約ファイル（[`AGENTS.md`](../AGENTS.md)、`.github/*`）のみです。

## CI 機械検査と人間レビューの分担

CI は構造・ハッシュ・Lean カーネル水準の `[論理的保証]` を機械的に強制し、人間のレビュアーは `[残存する穴]`（原典との意味的な整合性、比較ハーネスや生成器の網羅性、法的な許諾範囲）を判断します。CI の通過はマージの必要条件であり、十分条件ではありません。

| 観点 | CI が機械的に強制すること（`[論理的保証]`） | 人間のレビュアーが確認すること（`[残存する穴]`） |
| --- | --- | --- |
| **レイヤー境界と公理** | [`WeblibAudit.lean`](../tools/WeblibAudit.lean) が `.olean` の解決先、層別の直接 import、未使用の import 許可、`sorry` 不使用、推移的な使用公理（`propext`・`Classical.choice`・`Quot.sound` のみ）を検査。[`flake.nix`](../flake.nix) が `Decide`・`examples`・`Interop` を除いた環境で `Spec` を単独ビルド | 定義が不当に弱められたり循環していないか。状態・並行性・時刻・通信路・暗号処理に関する仮定や脅威モデルが明示されているか |
| **決定手続きの同値性（`↔`）** | `WeblibAudit.lean` と [`Evidence.lean`](../tools/Progress/Evidence.lean) が Lean カーネルの型構文木（`Expr`）上で、`decisions` の全定理が `False` や未参照の `Prop` 仮定を持たない `LHS ↔ RHS` を結論とし、片辺に `Decide` 関数・他辺に `Decide` 定数を含まない純粋な `Spec` 契約を分離していることを検査（依存証明引数はレポートに明示）。`Decide` モジュールや `Interop` 計上がある文書に `decisions` 登録を強制 | `Interop` の JSON アダプタや `compare.mjs` が `Decide` の出力の一部を捨てて比較していないか、`decisions` が条文の一部サブ述語だけを検証していないか、非決定仕様が過大近似（緩すぎ）になっていないか |
| **外部 Lean 依存** | [`tools/Policy.lean`](../tools/Policy.lean) がオフラインで [`lakefile.toml`](../lakefile.toml)・[`lake-manifest.json`](../lake-manifest.json)・[`lean.json`](lean.json) を照合。Nix がコミット付きの固定出力名と SHA-256 でソースを展開 | 保守状況、ライセンス互換性、ビルド負荷、import 範囲の最小性、前提条件の一致、撤退方針の妥当性 |
| **原典の版とインベントリ** | [`lake exe progress`](../tools/Progress/) が原典の SHA-256 と見出し構造、抜粋ブロック、`THIRD_PARTY_NOTICES.md` の見出しリンク、宣言済みの `modules` と推移的な `uses` の範囲に限定された公開 Lean 宣言の参照、レポートの再生成一致を検査し、CI ステップサマリーで `Excluded`・`Spec`・`Interop`・`Peers / bugs / contracts` の増減を報告 | `Spec` の定義がダミーのフラグや裁量の決め打ちなしにプロトコル型上で原典条文を忠実に表しているか、要件単位の `exclude` にプロトコル意味論が紛れていないか、地の文を含む全規範要件が漏れなく分離されているか |
| **差分 PBT と外部照合** | [`WeblibTest.lean`](../tools/WeblibTest.lean) と `lake exe progress check` が固定シード（`20261221`）で全スイートを実行し、スキップや不一致を拒否。[`peers.json`](peers.json) の許可と未使用許可を検証し、審査済み外部実装のみを `Interop` に計上。6 項目（`peer`・`section`・`kind`［`"bug"`/`"contract"`］・`input`・`theorem`・`note`）の `divergences` を検証して各文書レポートと `README(.ja).md` に出力 | 比較相手が（旧 API 向け正規表現グルーなしで）現役かつ慣用的な API を用いているか、生成器が境界入力を偏りなく覆い比較相手のバグを逆主張していないか、`divergences` の種別（`"bug"` と `"contract"`）および裁定が原典条文に照らして妥当か |
| **権利と出典表示** | `lake exe progress lint` が全インベントリの `rights.terms`・`rights.use` と権利表示アンカーを検査。Lake が `LICENSE` と `THIRD_PARTY_NOTICES.md` を同梱対象に設定 | 版ごとの発行元条件（IETF TLP のコード部品と本文の違いなど）、抜粋やテストデータ転載の許諾範囲、必要な著作権表示の文言 |
| **文書と翻訳** | CI が相対 Markdown リンク切れ、自動生成レポートの最新性、必須 `.ja.md` ペアの存在を検査 | 日英双方の記述の明瞭さ・正確さ、および docstring・解説ガイド・規範ルール間の一貫性 |
