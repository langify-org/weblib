# Weblib

[English](README.md) · **日本語** · [設計思想](docs/principles.ja.md) · [規格と数学の地図](docs/standards/README.ja.md)

**Web 標準の形式仕様と定理を集めた Lean 4 ライブラリ。**

同じ規格に従う二つの実装は、どこまで同じ振る舞いをするだろうか。

JSON Schema の判定器なら、同じ正規化済みスキーマと値に対する合否は一致する。この主張をそのまま Lean で書ける。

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
| [HTML](docs/html/README.ja.md) | 同じタグがどこで文字列になるか | タグの綴り、文字参照、字句解析と木構築、文書と断片、本文・属性値の往復 |
| [UTF-8 · RFC 3629](docs/standards/addresses.ja.md) | どのバイト列を文字列に戻せるか | バイト文法と Lean の UTF-8 検査・符号化の一致 |
| [URI · RFC 3986](docs/standards/addresses.ja.md) | 参照先はどの構成要素から決まるか | 汎用文法、相対解決、ドット要素の除去、パーセント復号 |
| [JSON · RFC 8259](docs/json/README.ja.md) | 文法に合う入力からどの値を得るか | 文法、UTF-8 での交換、表現可能性、受信側の選択 |
| [JSON Pointer · RFC 6901](docs/standards/porting.ja.md) | どのパスがどの値を指すか | 文法、エスケープ、URI フラグメント、選択の一意性と合成 |
| [JSON Schema Draft 2020-12](docs/jsonschema/README.ja.md) | どの条件で入力がスキーマを満たすか | [文書の意味](docs/jsonschema/document.ja.md)、参照、評価済みの位置、正規化した述語 |
| [JSON-RPC 2.0](docs/jsonrpc/README.ja.md) | どの要求にどの応答が許されるか | 要求と応答のテキスト、通知、エラー、バッチ、メソッド契約 |

JSON Schema と JSON-RPC は、文法に合う木から値を得るための[同じ規則](JsonText/Model.lean)を使う。その値について何を問うかは、各規格が決める。両者の間に直接の依存はない。

[バイト列から参照先まで](docs/standards/addresses.ja.md)では `京/a` というキー一つから UTF-8、URI、JSON Pointer、Schema の合成をたどる。各ガイドから原典の節、公開する定義、そこから導いた定理、証明の及ばない範囲へ進める。[設計思想](docs/principles.ja.md)では、新しい規格の書き方とレビューの観点を説明する。

## 規格を Lean に移す

[移植ガイド](docs/standards/porting.ja.md)では RFC の生成規則を `abnf%` で読み、`by prove_abnf` で正例と反例を証明する。参照を有限に展開できる規則には [`Abnf.codec`](Abnf/Codec.lean) で構文の型、パーサー、出力関数、正しさの証明をまとめて導ける。文章で書かれた条件には、入力と出力から型を選ぶ。例は [JSON Pointer](examples/JsonPointer.lean) と [JSON-RPC の通知](JsonRpc/Request.lean)。

[規格と数学の地図](docs/standards/README.ja.md)で次の定義を探し、[引用調査](docs/standards/references.ja.md)で原典の版を確かめ、[Std と Mathlib](docs/standards/reuse.ja.md)で再利用できるものを調べられる。

## 導入

Lean 4.37.1 のプロジェクトの `lakefile.toml` に追加し、`lake update weblib` を実行する。外部の Lean パッケージへの依存はない。

```toml
[[require]]
name = "weblib"
git = "https://github.com/langify-org/weblib.git"
rev = "f317d6b65302e05e9cd5ee6d3ce2033886a13795"
```

`import Weblib` で仕様と定理を読み込む。`Abnf`、`Utf8`、`Uri`、`JsonText`、`JsonPointer`、`JsonRpc`、`JsonSchema` は個別にも import できる。規則の転記には `Abnf.Notation`、例の証明探索には `Abnf.Witness`、合否の判定には `Abnf.Decision`、型付き構文には `Abnf.Codec` を使う。[旧 jsonrpc パッケージからの移行](docs/jsonrpc/implementation.ja.md)では依存先を置き換え、同じ import 名を使える。

## 証明を確かめる

このリポジトリでは `lake build` で仕様と定理を検査する。個々の定理が依存する公理も調べられる。

```sh
lake build
lake env lean --stdin <<'LEAN'
import Weblib
#print axioms Utf8.validate_iff
#print axioms Uri.resolve_iff
#print axioms JsonSchema.Draft202012.static_pointer
#print axioms Abnf.Codec.parse_iff
#print axioms JsonPointer.Derived.agree
#print axioms JsonPointer.isPointer_iff
#print axioms JsonText.Text.unique
#print axioms JsonText.Model.same_domain
#print axioms JsonSchema.Draft202012.judgment_iff
#print axioms JsonRpc.Protocol.TextExchange.correlated
LEAN
```

[JSON](docs/json/implementation.ja.md)、[JSON-RPC](docs/jsonrpc/implementation.ja.md)、[JSON Schema](docs/jsonschema/implementation.ja.md) の参照実装は任意で使える。[挨拶の例](examples/README.ja.md)では JSON-RPC と JSON Schema を組み合わせる。

[`bash tests/check.sh`](tests/check.sh) で Lean の検査と外部検査をまとめて実行できる。

| コマンド | 確かめること |
| --- | --- |
| `bash tests/check.sh proofs` | Lean だけで主要定理の公理依存、転記、実例を検査 |
| `bash tests/check.sh e2e 42` | シード 42 で JSON Pointer と JSON-RPC の差分検査を再現し、CLI の境界と JSON Schema の事例を照合 |

外部検査には Python 3.10 以降と Node.js（24 で確認）を使い、初回に[固定したテスト集](tests/jsonschema/upstream.json)を取得する。[JSONTestSuite との照合](docs/json/implementation.ja.md)は別途実行する。Linux では `nix flake check` も利用できる。
