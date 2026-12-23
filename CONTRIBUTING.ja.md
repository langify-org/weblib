# Weblib への貢献ガイド

[Weblib](README.ja.md) · [English](CONTRIBUTING.md) · [規範ポリシー体系](policy/README.ja.md) · [行動規範](CODE_OF_CONDUCT.ja.md) · [ガバナンス](GOVERNANCE.ja.md) · [セキュリティ](SECURITY.ja.md)

コントリビューションは 1 つの条文から始められます。固定された版と節を特定し、その規則と帰結を `Spec/` に定義・証明します。決定手続き（`Decide/`）、利用例（`examples/`）、外部照合（`Interop/`）は任意の拡張です。

作業を始める前に、[規範ポリシー体系と規則の 3 区分](policy/README.ja.md)、[アーキテクチャ・信頼境界と残存する 5 つの穴](policy/trust.ja.md)、[Lean 4 コーディング規約](policy/lean-style.ja.md)、および[再利用の棚卸し](docs/records/reuse.ja.md)を確認してください。

## 貢献トラックと完了定義（DoD）

取り組む内容に対応するトラックを選んでください。各トラックには最短手順と完了定義（Definition of Done: DoD）があります。

### 対象を提案する

1. [選定基準](policy/scope.ja.md)と[現在の対象一覧](docs/progress/targets.md)を確認します。必要な版が未登録であれば、原典への HTTPS リンク、アプリケーションをまたいで答えたい具体的な問い、証明で区別すべき 2 つのケース、依存する他規格を添えて Issue または PR で提案します。
2. [マイルストーンの更新手順](policy/coverage.ja.md#マイルストーンの更新)に従い、新規の個別文書は [`standards/selected.json`](standards/selected.json)、分野別の所属は [`standards/collections.json`](standards/collections.json) に追加します（`refresh` は自動収集カタログ自体の更新を提案するときのみ実行します）。

**完了定義（DoD）:** 新規文書 ID の追加と既存 ID の別規格群での再利用が PR で区別されていること。空インベントリやダミーの Lean 宣言・テストを追加していないこと。`lake exe progress lint` が通り、自動生成レポートが更新されていること。

### 条文の形式化

1. [対象一覧](docs/progress/targets.md)で固定された版と原典を確認します。[既存の定義](docs/standards/README.ja.md)（`lake exe progress find <id>`）、[引用関係の一覧](docs/standards/references.ja.md)、[再利用の棚卸し](docs/records/reuse.ja.md)を調べます。
2. [条文の移植ガイド](docs/standards/porting.ja.md)、[型の選び方](docs/standards/reuse.ja.md)、および [Lean 4 コーディング規約](policy/lean-style.ja.md)に従い、原典が区別するケースを潰さない型表現を選びます。文法が ABNF で与えられている場合は[文法から型とパーサーを導出](docs/standards/abnf.ja.md)できます。
3. 新規の `Spec/<Subject>.lean` ライブラリは [`lakefile.toml`](lakefile.toml)（`srcDir = "Spec"`）と [`Weblib.lean`](Weblib.lean) に登録し、固定した版と対象節を先頭の `/-! ... -/` docstring に明記します。
4. ほかの規格から参照される共有規則を変更するときは、`lake exe progress dependents <id>` で `uses`・`sourceRefs` の直接・間接の利用側を調べ、実際の Lean import を確認した上で、公開 API の境界を検査する識別例を `examples/` に残します（複数の版がある場合は同じ入力を両版で試します）。
5. [カバレッジ集計規約](policy/coverage.ja.md)に従って `standards/inventory/<id>.json` を更新し、参照する宣言を当該文書の `modules` と `uses` の範囲に収め、プロトコル外のホスト UI・運用散文は孤立したフラグ述語を作らず `exclude` に分類した上で、未着手の節・未対応の要件・`rights` 情報を保持します。上流へ還元できる汎用補題があれば [`docs/records/upstream.ja.md`](docs/records/upstream.ja.md)（および英語版 `upstream.md`）に記録します。

**完了定義（DoD）:** `lake test -- spec` が `sorry` なし・許可公理のみで通ること。インベントリから参照する宣言が非 `private`（公開）であること。分母が保護されていること（要件の分割・除外がある場合は PR で理由を説明）。`lake exe progress lint`（ピンや抜粋を変更した場合は `verify` も）が通ること。

### 決定手続き（`Decide/`）と差分 PBT（`Interop/`）

1. 実行可能な決定手続きは `Decide/<Subject>Decide.lean` に配置し、[`lakefile.toml`](lakefile.toml)（`srcDir = "Decide"`）への登録と [`WeblibDecide.lean`](WeblibDecide.lean) への `import` 追加を行います。`standards/inventory/<id>.json` の `decisions` にカーネル検査済みの双方向同値定理（`{"function": ..., "spec": ..., "iff": ...}`）を登録します（1 つの裁量を選んだ応用実装は `JsonRpcServer` のように `examples/` に配置します）。
2. [外部照合・差分 PBT 規約](policy/interop.ja.md)および[実行ガイド](Interop/README.ja.md)に従い、`Interop/<Subject>/` に `check.sh` と `peer.nix` を追加し、第三者実装を [`policy/peers.json`](policy/peers.json) に登録します。生成入力と固定テスト集・`examples/` を分離し、`WEBLIB_SEED` を尊重し、不一致時は縮小した反例で失敗させ、`implementation` 観測には審査済みの `peers` ID を付与し（リポジトリ内の `model` のみでは `Interop` 0% 計上）、外部実装側のバグや別契約の境界は最小再現 `input` と `Spec` 定理を伴う `divergences` として記録します。

**完了定義（DoD）:** `lake test -- proofs`、該当する `lake test -- <Subject>`、`nix develop .#interop -c lake exe progress write`、および `nix flake check` がすべて `0 skipped, 0 failed` で通り、[残存する 5 つの穴](policy/trust.ja.md#残存する-5-つの穴機械検査が閉じない監査境界)が確認されていること。

### ドキュメント・翻訳とメタ層（TCB）の変更

1. 解説やチュートリアルは [`docs/`](docs/README.ja.md)、再利用・還元の調査記録は [`docs/records/`](docs/records/reuse.ja.md) に配置します。
2. **メタ層（規範・監査基盤 TCB）の変更は規格作業と分離する。** 規範文書（`policy/*.md`、`*.ja.md`）、検査ロジック（`tools/AuditAll.lean` へのターゲット登録を除く `tools/`）、サンドボックス・共通ハーネス（`flake.nix`、`Interop/default.nix`、`Interop/observations.mjs`、`Interop/WeblibInterop.lean`）、`AGENTS.md`、`.github/` は Weblib の監査 TCB です（[通常作業と監査基盤の 2 層分離](policy/README.ja.md#通常作業と監査基盤tcbの-2-層分離)を参照）。規格の PR を通すために TCB を書き換えてはならず、ルールやツールの変更は単独のメタ PR として提案し、対応する [Lean テスト](tools/Tests/)（`lake lean tools/Tests/Progress.lean` など）を更新してください。

**完了定義（DoD）:** すべての相対リンクと見出しアンカーが解決できること、単体テストが通ること、英語版（`*.md`）と日本語版（`*.ja.md`）が対で同期されていること。

## 自動生成ファイルとマージ競合の解決手順

- **自動生成領域を手で編集しない。** [`docs/progress/`](docs/progress/) 配下のファイル、および [`README.md`](README.md)・[`README.ja.md`](README.ja.md) 内の `<!-- progress:start -->` から `<!-- progress:end -->` までの領域は、`nix develop .#interop -c lake exe progress write` によって決定的に生成されます。手書きの README 本文は必ずマーカーの外側に置いてください。
- **マージ競合の解決方法。** `docs/progress/*` や README のマーカー内でマージ競合が起きた場合は、まずコードと `standards/inventory/` の変更を統合してから、`nix develop .#interop -c lake exe progress write` を 1 回実行して再生成で解決します。同じ `standards/inventory/<id>.json` に対する並行編集を統合する際は、安定した要件 ID をキーにマージし、未対応要件を含め各要件が重複なく 1 回ずつ残るようにしてください。
- **Nix 実行前の Git 登録。** Nix flake は Git が認識しているパスのみを入力に含めます。新規ファイルを追加したときは、`nix develop` や `nix flake check` を実行する前にステージするか `git add -N <path>` を実行してください。

## 言語と日英バイリンガル（`.ja.md`）ポリシー

- **英語正本。** Lean の識別子、モジュール名、インベントリのキー、および規範定義の解釈上の正本は英語とします。
- **`.ja.md` ペアの必須維持。** 人間向けの手書き Markdown ファイルはすべて、マージ時点で英語版（`*.md`）と日本語版（`*.ja.md`）が揃っていることを必須とします。ペアの存在は CI で検査し、翻訳内容が一致しているかは人が確認します。単一言語とする例外は、自動生成レポート（`docs/progress/*.md`）、法務・権利ファイル（[`LICENSE`](LICENSE), [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md)）、およびエージェント・GitHub 予約ファイル（`AGENTS.md`, `.github/*`）のみです。
- **Issue / PR の言語と非日本語話者へのサポート。** Issue、Discussions、Pull Request での議論や説明は**英語・日本語どちらで書いても構いません**。日本語を書かないコントリビューターがドキュメントを編集する場合は、AI 翻訳による `.ja.md` 下書きを添付するか、PR テンプレートの「Translation help requested from maintainer」にチェックを入れてメンテナに翻訳サポートを依頼できます。

## AI 支援コントリビューションの方針

コーディング・証明探索・翻訳における AI ツールの利用は歓迎しており、主な箇所で利用した場合は PR チェックリストでの開示を推奨します。ただし、**提出されるすべての変更に対する最終責任は人間のコントリビューター本人が負います**。

1. **原典との忠実性と残存する穴の確認。** 固定された原典の該当条文を自分自身で読み、[残存する 5 つの穴](policy/trust.ja.md#残存する-5-つの穴機械検査が閉じない監査境界)に照らして、`Spec` の定義、`Decide` の同値橋渡し、比較アダプタの射影、インベントリの要件分類が境界ケースを落としたり要件を弱めたりしていないことを確認してください。
2. **ライセンスと権利関係の確認。** 互換性のない条件を持つ規格本文、文法、外部テストデータが未審査・無表示のまま混入していないかを確認し、必要な `rights` 記録と [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md) の更新を行ってください。
3. **レビューでの説明責任。** コードレビューにおいて型設計や証明の前提を自分の言葉で説明できるようにし、また人間の明示的な許可なく自動エージェントに外部の上流リポジトリへ投稿させないでください。

## レビューと検査

1. **原典を読む。** 版と節を確認し、必須条件と推奨・裁量を区別します。たとえば [JSON](docs/json/README.ja.md) におけるメンバー名の一意性は推奨であり、重複時の扱いは受信側の方針に依存します。
2. **定理の型を読む。** 何が仮定で、どんな入力が除外されているかを確認します。[Ping](examples/JsonRpc/Ping.lean) のように実装から独立した契約があるかも確かめます。
3. **実行経路とアダプタをたどる。** `↔` 定理中の関数から JSON 変換アダプタ・外部比較スクリプトまでたどり、情報の欠落や外部 I/O の前提を確認します。

定義、定理の型、推移的に使用した公理はリポジトリのルートで次のように確認できます。

```sh
lake build JsonSchemaDecide
lake env lean --stdin <<'LEAN'
import JsonSchemaDecide
#print JsonSchema.Schema.Satisfies
#check JsonSchema.Schema.validate_iff
#print axioms JsonSchema.Schema.validate_iff
LEAN
```

- `lake test -- spec` は [`Weblib.lean`](Weblib.lean) と `Spec` の各モジュールを監査します。仕様、Lean 同梱の `Init`・`Std`・`Lean`、および [`spec` 向けに審査した外部モジュール](policy/lean.json)のみを直接 import できます。
- `lake test -- proofs` は[監査対象](tools/AuditAll.lean)に `Decide/`・[`WeblibDecide.lean`](WeblibDecide.lean) と監査対象の実例（`JsonRpcServer`・`Greeting`）を加え、任意の Mathlib 連携を除くすべての実例も検査します。

[公理の監査](tools/WeblibAudit.lean)は双方で行われ、推移的に許可される公理は `propext`・`Classical.choice`・`Quot.sound` の 3 つのみです。Lean カーネルが検査するのは定義に対する証明と `↔` の外延的一致であり、原典の文章がその定義に忠実に写されているかは人間がレビューします。

## ローカル環境での検査コマンド

リポジトリのルートで実行します。最初の 2 つは Lean 4.37.1 単体で動作し、Nix コマンドは Linux を対象としています。外部照合の詳細は [Interop](Interop/README.ja.md) を参照してください。

| 目的 | コマンド |
| --- | --- |
| 仕様と定理を検査する | `lake test -- spec` |
| 決定手続きと実例も検査する（任意の Mathlib 連携を除く） | `lake test -- proofs` |
| 依存先・固定版・審査記録を Lean で照合する | `lake exe policy` |
| Markdown の相対リンク・見出しアンカー・`.ja.md` ペアを検査する | `lake exe docs` |
| インベントリの構造と権利表示リンクを検査する | `lake exe progress lint` |
| 本体の開発環境に入る（Lean・curl・XMLStarlet） | `nix develop` |
| 仕様だけの開発環境に入る | `nix develop .#spec` |
| 外部照合を全件実行する | `nix develop .#interop -c lake test -- interop` |
| 一つのスイートを実行する（例は URI） | `nix develop .#uri -c lake test -- Uri` |
| README のカバレッジ領域と `docs/progress/` を再生成する | `nix develop .#interop -c lake exe progress write` |
| 仕様の単独ビルドから外部照合まで一括検査する | `nix flake check` |

<details>
<summary>開発環境の Lean を更新するとき</summary>

[`lean-toolchain`](lean-toolchain) と [`flake.nix`](flake.nix) の `lean-nixpkgs` リビジョンが同じバージョンの Lean を指すように同時に更新します。`nix flake lock` を実行し、新しい開発シェルに入って一度 `lake clean` を実行してからビルドを検査してください。

</details>

## 投稿のライセンスと原典の権利

別段の明示がない限り、Weblib への組み込みを意図して提出された独自の貢献には [Apache License 2.0 第 5 条](LICENSE)が適用されます。投稿する権限があることを確認し、異なる条件が含まれる場合は提出前に相談してください。

規格の文法・例・テストデータなどを転載または改変する場合は、[原典と第三者の権利](policy/trust.ja.md#原典と第三者の権利)を確認し、出典・版・利用箇所・変更点と必要な著作権表示を記録した上で、該当する[インベントリ](policy/coverage.ja.md)と [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md) を更新してください。
