# Weblib

[English](README.md) · **日本語** · [ドキュメント](docs/README.ja.md) · [設計方針](docs/principles.ja.md)

**Weblib は、JSON や JSON-RPC などの Web 標準が定めるルールを Lean 4 で書いたライブラリです。** 規格の条文を読みながら具体例を試したり、自分の実装がルールを満たすことを証明したりできます。

## 例　日付の書式と、実在する日付

`2024-02-29` と `2025-02-29` はどちらも年・月・日の桁数が合っています。実際に2月29日があるのは、うるう年の2024年だけです。

```lean
import FullDate

#eval FullDate.isValid "2024-02-29"  -- true
#eval FullDate.isValid "2025-02-29"  -- false
```

Weblib では「書式に合う」を `Shape`、「暦に存在する」を `Valid` と書き分けます。[うるう日の解説](docs/standards/date.ja.md)では、判定結果の読み方から、実在する日付は必ず書式にも合うという証明までを追えます。

## 形式化した規格と外部照合

規格名から各章を読めます。**差分 PBT** はランダムに生成した入力を別の実装やモデルにも渡し、結果を比べる検査です。右の二列は「一致した件数 / 照合した件数」です。「—」は専用の検査がないことを示します。

| 規格 | Lean で定義した範囲 | 差分 PBT | 公開テスト集 |
| --- | --- | --- | --- |
| [JSON · RFC 8259](docs/json/README.ja.md) | テキストの文法、構文木、値の解釈 | — | 283 / 283 |
| [JSON Schema · 2020-12](docs/jsonschema/README.ja.md) | 文書の評価と値の検証 | — | 文書評価 1,392 / 1,392 |
| [JSON-RPC 2.0](docs/jsonrpc/README.ja.md) | 要求、通知、バッチで許される応答 | [逐次処理 48 / 48 バッチ](Interop/JsonRpc/) | — |
| [JSON Pointer · RFC 6901](docs/standards/addresses.ja.md) | キー列への復号と値の選択 | [復号 128 / 128 件](Interop/JsonPointer/) | 34 / 34 |
| [相対 JSON Pointer · draft -01](Spec/JsonPointer/Relative.lean) | 階層数とその後に続く構文 | — | 29 / 29 |
| [URI · RFC 3986](docs/standards/addresses.ja.md) | URI と URI 参照の構文、相対参照の解決 | — | 構文 72 / 72 |
| [日付 · RFC 3339](docs/standards/date.ja.md) | 年月日の書式と暦の条件 | — | 76 / 76 |
| [UUID · RFC 4122](Spec/Uuid.lean) | ハイフンで区切った十六進表記 | — | 23 / 23 |
| [UTF-8 · RFC 3629](docs/standards/addresses.ja.md) | バイト列の文法と文字列の符号化 | — | — |
| [ABNF · RFC 5234](docs/standards/abnf.ja.md) | 文法規則、導出、型とパーサーの生成 | — | — |

**数字の読み方**　PBT は既定のシードでの一回分です。JSON は期待結果が指定された事例を数えています。JSON Schema の文書評価と同じ事例のうち、コマンドライン版が扱えるのは 920 / 1,392 件です。別集計の `format` は、上表のポインター・URI・日付・UUID にまたがる **6 / 19 形式、234 / 810 件**に対応しています。いずれも規格全体の形式化率は表しません。

[定義・証明・実装の一覧](docs/README.ja.md) · [照合の範囲と再現方法](Interop/README.ja.md) · リポジトリで `nix run .#coverage` を実行すると手元の結果を確認できます。

## 使い始める

Lean 4.37.1 のプロジェクトで `lakefile.toml` に次を追加し、`lake update weblib` を実行します。

```toml
[[require]]
name = "weblib"
git = "https://github.com/langify-org/weblib.git"
rev = "2d6223ec7c2b074bba227d643db3ff4f4e435371"
```

上の例を `DateExample.lean` に保存し、`lake lean DateExample.lean` で実行できます。`import Weblib` で全分野の仕様を、`import FullDate` のように書くと必要な分野だけを読み込めます。外部の Lean パッケージは不要です。

このリポジトリを取得した場合は、ルートで `lake test -- spec` を実行すると仕様と証明をまとめて検査できます。[規格を Lean に移す手順](docs/standards/porting.ja.md)と[外部照合の実行方法](Interop/README.ja.md)も用意しています。
