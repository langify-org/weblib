# Weblib への貢献

[Weblib](README.ja.md) · [English](CONTRIBUTING.md) · [規約とレビューの分担](policy/README.ja.md)

新しい規格は一つの条文から始められます。対象の版と節を明記し、規則を表す定義とそこから導ける定理を `Spec` に置きます。参照実装や外部照合は必要に応じて追加します。

定義を追加する前に、[依存・還元・信頼性の方針](policy/trust.ja.md)と[再利用の棚卸し](docs/records/reuse.ja.md)を確認します。再利用の判断と[上流への還元候補](docs/records/upstream.ja.md)を該当する PR に記載します。

## 対象を提案する

[選定基準](policy/scope.ja.md)と[現在の対象](docs/progress/targets.md)を確認します。必要な版がなければ、原典へのリンクと、その仕様を使って答えたい具体的な問いを添えて提案します。証明で区別したい二つのケースと、依存するほかの仕様を示してください。

[一覧の更新手順](policy/coverage.ja.md#マイルストーンの更新)に沿って作業し、新しい文書の追加と、既存の文書 ID を別の規格群でも使う場合を PR で区別します。Lean のコードや棚卸しに着手する前に、対象の追加だけをレビューできます。

## 条文の形式化

1. [対象一覧](docs/progress/targets.md)で版と原典を確認し、[既存の定義](docs/standards/README.ja.md)を探す。[引用調査](docs/standards/references.ja.md)に含まれる規格はその結果も参照する
2. [Lean の規約](policy/lean-style.ja.md)と[移植ガイド](docs/standards/porting.ja.md)に沿って規格が区別する例を選び、[Lean と Std の型](docs/standards/reuse.ja.md)で違いを表現できるか確かめる
3. 文法が ABNF で与えられていれば[文法から型とパーサーを導く](docs/standards/abnf.ja.md)

共通の規則を変更するときは、`python3 tools/progress dependents rfc5234` の ID を変更対象に置き換えて実行します。`uses` と `sourceRefs` から直接・間接の利用側への最短経路を各 1 本表示します。実際の import も確認し、公開 API で違いを確かめられる例を `examples/` に残すと通常の証明検査で実行されます。版による違いは同じ入力で両版を試します。

## カバレッジを記録する

[対象文書](docs/progress/targets.md)と[棚卸しの規則](policy/coverage.ja.md)を確認します。Lean の宣言とともに未対応の要件も残します。証明付きの操作には契約・関数・定理を、[差分 PBT](policy/interop.ja.md) で比較した要件には実際の観測条件を対応付けます。レビューでは残る課題と分母の変更点を伝えます。

大きな文書は対象の節に名前を付け、残りを未分類として記録します。[HTML](docs/progress/whatwg-html.md#scopes) では文書内の SSE を個別に表示しています。参照するアルゴリズムの版を固定し、抜粋とともに `python3 tools/progress verify` で照合します。同じ節の表示範囲を増やしても進捗には加算しません。

既存実装との比較と、独立に書いたモデルとの比較を区別します。差が出たら最小の再現例を残して原典を確認し、別の相手を使う場合はその比較範囲を説明します。

構造の確認には `python3 tools/progress lint` を使います。`nix develop -c python3 tools/progress write` で日英 README と詳細レポートを再生成し、生成結果も変更に含めます。[並列作業](AGENTS.md)では統合後に一度だけ再生成できます。

## レビューと検査

1. **原典を読む**　版と節を確認し、必須条件と推奨を区別します。たとえば [JSON](docs/json/README.ja.md) での名前の一意性は受信方針に関わります。
2. **定理の型を読む**　何が仮定か、どんな入力を除外したかを確認します。[Ping](examples/JsonRpc/Ping.lean) のように実装から独立した契約があるかも重要です。
3. **実行経路をたどる**　定理中の関数を実際に呼ぶ箇所までたどります。前後の変換、外部 I/O、コンパイラとランタイムの挙動には別の検討が必要です。

定義、定理の型、使った公理はリポジトリのルートで次のように確認できます。

```sh
lake build JsonSchemaLean
lake env lean --stdin <<'LEAN'
import JsonSchemaLean
#print JsonSchema.Conforms
#check JsonSchema.Schema.validate_conforms
#print axioms JsonSchema.Schema.validate_conforms
LEAN
```

- `lake test -- spec` は [Weblib](Weblib.lean) と Spec の各モジュールを監査します。仕様、Lean 同梱の `Init`・`Std`・`Lean`、[Spec 向けに審査した外部モジュール](policy/lean.json)を直接 import できます。
- `lake test -- proofs` は [監査対象](tools/AuditAll.lean)に Impl と Greeting を加え、任意の Mathlib 連携を除く実例も Lean で検査します。

[公理の監査](tools/WeblibAudit.lean)は両方で行います。対象の宣言から推移的に使える公理は `propext`、`Classical.choice`、`Quot.sound` の 3 つです。Lean カーネルが検査するのは定義からの証明です。原文をその定義に移した判断は人が確認します。

## リポジトリで検査する

最初の 2 つは Lean 4.37.1 だけで実行できます。Nix の設定は Linux 向けです。外部照合で使う実装とデータは [Interop](Interop/README.ja.md) にまとめています。

| 目的 | コマンド |
| --- | --- |
| 仕様と定理を検査する | `lake test -- spec` |
| 参照実装と実例も検査する（任意の Mathlib 連携を除く） | `lake test -- proofs` |
| 依存先・固定版・審査記録を Python 3.11 以上で照合する | `python3 tools/policy/check.py` |
| 仕様だけの開発環境に入る | `nix develop .#spec` |
| 外部照合の結果を表にする | `nix run .#coverage > coverage.md` |
| 仕様の単独ビルドから外部照合まで一通り検査する | `nix flake check` |

<details>
<summary>開発環境の Lean を更新するとき</summary>

[`lean-toolchain`](lean-toolchain) と [`flake.nix`](flake.nix) の `lean-nixpkgs` が同じ版の Lean を選ぶように変更します。`nix flake lock` を実行し、新しい開発環境で `lake clean` を一度実行してから検査します。

</details>

## 投稿のライセンス

Weblib への組み込みを意図して提出する独自の貢献には、別段の明示がない限り [Apache License 2.0 第5条](LICENSE)が適用されます。投稿する権限を確認し、異なる条件があるときは提出前に相談してください。

規格の文法・例・テストデータなどを転載または改変する場合は、[原典の条件](policy/trust.ja.md#原典と第三者の権利)を確認します。出典・版・利用箇所・変更点と必要な表示を記録し、該当する[規格台帳](policy/coverage.ja.md)と[第三者の権利表示](THIRD_PARTY_NOTICES.md)を更新してください。
