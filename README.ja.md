# Weblib

[English](README.md) · **日本語** · [設計思想](docs/principles.ja.md)

**Web 標準の形式仕様と定理を集めた Lean 4 ライブラリ。**

同じ規格に従う二つの実装は、どこまで同じ振る舞いをするだろうか。

JSON Schema の判定器なら、同じスキーマと値に対する合否は一致する。Weblib が扱う範囲では、この主張をそのまま Lean で書ける。

```lean
import Weblib
open JsonSchema

example {f g : Schema → Value → Bool}
    (hf : Conforms f) (hg : Conforms g) : f = g :=
  hf.agree hg
```

[`Conforms`](JsonSchema/Conformance.lean) は、正規化済みのスキーマと値のすべてについて、判定の成功と [`Satisfies`](JsonSchema/Schema.lean) が同値であることを求める。これだけで二つの判定関数が等しいと分かる。実行時間や診断文はこの型に含まれない。

一方、JSON-RPC のサーバーは同じバッチに異なる順序で応答できる。[順列の定理](JsonRpc/Batch/Permutation.lean)は、順序が変わっても ID ごとの応答数が保たれることを示す。

## 規格から読む

| 規格 | Weblib での問い | 現在の範囲 |
| --- | --- | --- |
| [JSON · RFC 8259](docs/json/README.ja.md) | 文法に合う入力からどの値を得るか | 文法、UTF-8 での交換、受信側の選択、パーサーの契約 |
| [JSON-RPC 2.0](docs/jsonrpc/README.ja.md) | どの要求にどの応答が許されるか | パース結果、通知、エラー、バッチ、メソッド契約 |
| [JSON Schema Draft 2020-12](docs/jsonschema/README.ja.md) | 二つの値をスキーマで区別できるか | 参照を含まない部分の正規化済みスキーマと値 |

各ガイドから原典の節、公開する定義、そこから導いた定理、証明の及ばない範囲へ進める。[設計思想](docs/principles.ja.md)では、新しい規格の書き方とレビューの観点を説明する。

## 導入

Lean 4.37.1 のプロジェクトの `lakefile.toml` に追加し、`lake update weblib` を実行する。外部の Lean パッケージへの依存はない。

```toml
[[require]]
name = "weblib"
git = "https://github.com/langify-org/weblib.git"
rev = "50cc4d3ab6a83c35c05e3c2d770e4f7497d02323"
```

`import Weblib` は三つの理論と [JSON テキストをスキーマの値に結ぶ定義](JsonSchema/FromText.lean)を読み込む。`JsonText`、`JsonRpc`、`JsonSchema` は個別にも import できる。[旧 jsonrpc パッケージからの移行](docs/jsonrpc/implementation.ja.md)では依存先を置き換え、同じ import 名を使える。

## 証明を確かめる

このリポジトリでは `lake build` で仕様と定理を検査する。個々の定理が依存する公理も調べられる。

```sh
lake build
lake env lean --stdin <<'LEAN'
import Weblib
#print axioms JsonText.Text.unique
#print axioms JsonSchema.instance_iff
#print axioms JsonSchema.Conforms.agree
#print axioms JsonRpc.Compliant.silent
LEAN
```

[JSON](docs/json/implementation.ja.md)、[JSON-RPC](docs/jsonrpc/implementation.ja.md)、[JSON Schema](docs/jsonschema/implementation.ja.md) の参照実装は任意で使える。[挨拶の例](examples/README.ja.md)では JSON-RPC と JSON Schema を組み合わせる。実装の適合性証明と外部検査は [`bash tests/check.sh`](tests/check.sh) で行う。Python 3.10 以降を使い、初回に[固定したテスト集](tests/jsonschema/upstream.json)を取得する。[JSONTestSuite との照合](docs/json/implementation.ja.md)は別途実行する。Linux では `nix flake check` も利用できる。
