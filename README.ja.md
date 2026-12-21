# Weblib

[English](README.md) · **日本語** · [設計思想](docs/principles.ja.md) · [規格と数学の地図](docs/standards/README.ja.md)

**Web 標準の形式仕様と定理を集めた Lean 4 ライブラリ。**

## 二つの JSON を何で区別できるか

例えば `1` と `1.0` は書き方が違っても、JSON Schema では同じ数を表す。もっと一般に、二つのテキストを区別できる正規化済みスキーマが一つでもあれば、値を一つ指定する `const` だけで区別できる。

[この定理 `acceptsText_iff_const`](Spec/JsonSchema/FromText.lean) は、片方だけが値を表す場合にも成り立つ。どちらも値を表さない場合は、すべてのスキーマが両方を拒否する。パーサーを一つも選ばずに、[値の等しさ](Spec/JsonSchema/Invariance.lean)と[テキストの意味](Spec/JsonText/Model.lean)から導ける。

## 実装はどこまで自由か

同じ規格に従う二つの実装は、どこまで同じ振る舞いをするだろうか。

JSON Schema の判定器なら、同じ正規化済みスキーマと値に対する合否は一致する。この主張をそのまま Lean で書ける。

```lean
import Weblib
open JsonSchema

example {f g : Schema → Value → Bool}
    (hf : Conforms f) (hg : Conforms g) : f = g :=
  hf.agree hg
```

[`Conforms`](Spec/JsonSchema/Conformance.lean) は、正規化済みのスキーマと値のすべてについて、判定の成功と [`Satisfies`](Spec/JsonSchema/Schema.lean) が同値であることを求める。これだけで二つの判定関数が等しいと分かる。実行時間や診断文はこの型に含まれない。

一方、JSON-RPC のサーバーは同じバッチに異なる順序で応答できる。[順列の定理](Spec/JsonRpc/Batch/Permutation.lean)は、順序が変わっても ID ごとの応答数が保たれることを示す。

## 一つの規格をたどる

左から、解説、[仕様と定理](Spec/)、[参照実装と適合性証明](Impl/)、[外部との照合](Interop/README.ja.md)へ進める。「—」は独立した実装や照合を設けていない箇所。仕様には直接計算できる定義もある。

| 規格と解説 | Spec | Impl | Interop |
| --- | --- | --- | --- |
| [ABNF · RFC 5234](docs/standards/porting.ja.md) | [文法と導出](Spec/Abnf.lean)・[型付き構文](Spec/Abnf/Codec.lean) | — | — |
| [UTF-8 · RFC 3629](docs/standards/addresses.ja.md) | [バイト文法と Lean の符号化](Spec/Utf8.lean) | — | — |
| [URI · RFC 3986](docs/standards/addresses.ja.md) | [相対参照の解決](Spec/Uri.lean) | — | — |
| [JSON · RFC 8259](docs/json/README.ja.md) | [テキストと木](Spec/JsonText.lean) | [パーサー](Impl/JsonTextLean.lean) | [JSONTestSuite](Interop/JsonText/) |
| [JSON Pointer · RFC 6901](docs/standards/porting.ja.md) | [値の選択](Spec/JsonPointer.lean)・[復号の一致](Spec/JsonPointer/Derived.lean) | — | [キー列](Interop/JsonPointer/) |
| [JSON Schema · 2020-12](docs/jsonschema/README.ja.md) | [文書の意味](Spec/JsonSchema/Document.lean)・[値の述語](Spec/JsonSchema/Schema.lean) | [正規化後の判定](Impl/JsonSchemaLean/Correctness.lean) | [公式テスト集](Interop/JsonSchema/) |
| [JSON-RPC 2.0](docs/jsonrpc/README.ja.md) | [許される応答](Spec/JsonRpc/Server/Defs.lean) | [逐次サーバー](Impl/JsonRpcLean/Conformance.lean) | [状態を持つバッチ](Interop/JsonRpc/) |

JSON Schema と JSON-RPC は、文法に合う木から値を得るための[同じ規則](Spec/JsonText/Model.lean)を使う。その値について何を問うかは、各規格が決める。両者の間に直接の依存はない。

[バイト列から参照先まで](docs/standards/addresses.ja.md)では `京/a` というキー一つから UTF-8、URI、JSON Pointer、Schema の合成をたどる。各ガイドから原典の節、公開する定義、そこから導いた定理、証明の及ばない範囲へ進める。[設計思想](docs/principles.ja.md)では、新しい規格の書き方とレビューの観点を説明する。

## 規格を Lean に移す

[移植ガイド](docs/standards/porting.ja.md)では RFC の生成規則を `abnf%` で読み、`by prove_abnf` で正例と反例を証明する。参照を有限に展開できる規則には [`Abnf.codec`](Spec/Abnf/Codec.lean) で構文の型、パーサー、出力関数、正しさの証明をまとめて導ける。文章で書かれた条件には、入力と出力から型を選ぶ。例は [JSON Pointer](examples/JsonPointer.lean) と [JSON-RPC の通知](Spec/JsonRpc/Request.lean)。

[規格と数学の地図](docs/standards/README.ja.md)で次の定義を探し、[引用調査](docs/standards/references.ja.md)で原典の版を確かめ、[Std と Mathlib](docs/standards/reuse.ja.md)で再利用できるものを調べられる。

## 導入

Lean 4.37.1 のプロジェクトの `lakefile.toml` に追加し、`lake update weblib` を実行する。外部の Lean パッケージへの依存はない。

```toml
[[require]]
name = "weblib"
git = "https://github.com/langify-org/weblib.git"
rev = "d9f0b14d875a31298c35795f9054b5a65517baa6"
```

`import Weblib` で仕様と定理を読み込める。ディレクトリを移動しても公開モジュール名は従来どおり。

- 個別の仕様には `Abnf`、`Utf8`、`Uri`、`JsonText`、`JsonPointer`、`JsonRpc`、`JsonSchema` を使う。
- ABNF の転記には `Abnf.Notation`、例の証明探索には `Abnf.Witness`、合否の判定には `Abnf.Decision`、型付き構文には `Abnf.Codec` を使う。
- 参照実装は [`JsonTextLean`](docs/json/implementation.ja.md)、[`JsonRpcLean`](docs/jsonrpc/implementation.ja.md)、[`JsonSchemaLean`](docs/jsonschema/implementation.ja.md) を必要な分だけ import する。[旧 jsonrpc パッケージからの移行](docs/jsonrpc/implementation.ja.md)では同じ import 名を使える。

## 検証する

リポジトリのルートで実行する。`Spec` と `Impl` の検査には Lean のツールチェーンだけで足りる。

| コマンド | 対象 |
| --- | --- |
| `lake build` | `import Weblib` で読める仕様と定理 |
| `lake test -- spec` | 仕様だけで[依存関係と公理を検査](tools/WeblibAudit.lean)。実装や外部ツールは不要 |
| `lake test -- proofs` | 参照実装も含む[公理依存の検査](tools/AuditAll.lean)と実例 |
| `nix run .#coverage > coverage.md` | 外部照合の実測結果を Markdown の表に保存 |
| `lake test -- JsonSchema` | JSON Schema の外部照合だけ |
| `WEBLIB_SEED=42 lake test -- JsonRpc` | 指定したシードでバッチの差分検査を再現 |
| `lake test` | 証明とすべての外部照合。実行しなかった検査も表示 |

[外部照合の手引き](Interop/README.ja.md)に必要なツール、データの取得、結果の読み方をまとめた。Linux では `nix develop .#spec` で Lean だけの環境に入り、`nix flake check` で仕様の単独検査と全照合を実行できる。[挨拶の例](examples/README.ja.md)では JSON-RPC と JSON Schema を組み合わせる。
