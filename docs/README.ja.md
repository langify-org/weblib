# Weblib の読み方

[Weblib](../README.ja.md) · [English](README.md)

## まず一つ、規格を読んでみる

[うるう日の例](standards/date.ja.md)では、文字列を受け取ってから日付として判定するまでを追う。Lean に初めて触れる人向けに、記号の読み方と実行手順もここにまとめた。

| こんなとき | 読む章 | 分かること |
| --- | --- | --- |
| 同じ名前のキーが二つ届いた | [JSON](json/README.ja.md) | 文法に合うことと、受信側が値を取り出せることの違い |
| 必須にしたはずの項目がなくても検査を通る | [JSON Schema](jsonschema/README.ja.md) | `properties` と `required` の役割 |
| 通知と通常の呼び出しをまとめて送った | [JSON-RPC](jsonrpc/README.ja.md) | どの要求に応答が必要か。順番を変えても何が保たれるか |
| `$ref` が日本語やスラッシュを含むキーを指す | [バイト列から参照先まで](standards/addresses.ja.md) | UTF-8、URI、JSON Pointer を適用する順番 |
| 受け取った引数を検査してから処理したい | [挨拶サーバー](../examples/README.ja.md) | 検査済みの値を Lean の関数に渡す方法 |

## 定義や証明を探す

**Spec** に規格の条件と定理がある。**Impl** では一つの実装を選び、その条件をどこまで満たすかを証明する。**Interop** は別の実装や公開された事例と結果を比べる。「—」は独立した実装や照合がない箇所。日付のように仕様の定義を直接実行できる場合もある。

| 規格と解説 | Spec | Impl | Interop |
| --- | --- | --- | --- |
| [ABNF · RFC 5234](standards/abnf.ja.md) | [文法と導出](../Spec/Abnf.lean)・[型付き構文](../Spec/Abnf/Codec.lean) | — | — |
| [UTF-8 · RFC 3629](standards/addresses.ja.md) | [バイト文法と Lean の符号化](../Spec/Utf8.lean) | — | — |
| [日付 · RFC 3339](standards/date.ja.md) | [表記と暦](../Spec/FullDate.lean) | — | [date](../Interop/JsonSchema/) |
| [UUID · RFC 4122](standards/README.ja.md) | [文字列表現](../Spec/Uuid.lean) | — | [uuid](../Interop/JsonSchema/) |
| [URI · RFC 3986](standards/addresses.ja.md) | [相対参照の解決](../Spec/Uri.lean) | — | — |
| [JSON · RFC 8259](json/README.ja.md) | [テキストと木](../Spec/JsonText.lean) | [パーサー](../Impl/JsonTextLean.lean) | [JSONTestSuite](../Interop/JsonText/) |
| [JSON Pointer · RFC 6901](standards/addresses.ja.md) | [値の選択](../Spec/JsonPointer.lean)・[復号の一致](../Spec/JsonPointer/Derived.lean) | — | [キー列](../Interop/JsonPointer/) |
| [相対 JSON Pointer · draft -01](standards/README.ja.md) | [構文](../Spec/JsonPointer/Relative.lean) | — | [relative-json-pointer](../Interop/JsonSchema/) |
| [JSON Schema · 2020-12](jsonschema/README.ja.md) | [文書の意味](../Spec/JsonSchema/Document.lean)・[値の述語](../Spec/JsonSchema/Schema.lean) | [正規化後の判定](../Impl/JsonSchemaLean/Correctness.lean) | [公式テスト集](../Interop/JsonSchema/) |
| [JSON-RPC 2.0](jsonrpc/README.ja.md) | [許される応答](../Spec/JsonRpc/Server/Defs.lean) | [逐次サーバー](../Impl/JsonRpcLean/Conformance.lean) | [状態を持つバッチ](../Interop/JsonRpc/) |

## 手元で確かめる

リポジトリのルートで実行する。最初の二つは Lean 4.37.1 だけで使える。

| 目的 | コマンド |
| --- | --- |
| 仕様と定理を検査する | `lake test -- spec` |
| 参照実装の証明と実例も検査する | `lake test -- proofs` |
| 仕様だけの開発環境に入る | `nix develop .#spec` |
| 外部照合の結果を表にする | `nix run .#coverage > coverage.md` |
| 仕様の単独ビルドから外部照合まで一通り検査する | `nix flake check` |

## 規格を追加する

1. [規格の地図](standards/README.ja.md)で、必要な定義と既存の章を探す。[引用調査](standards/references.ja.md)では原典がどの版を参照したかを調べられる。
2. [移植ガイド](standards/porting.ja.md)で条文を一つ選び、正しい例と誤りやすい例を対にして Lean に移す。[Std と Mathlib](standards/reuse.ja.md)で既存の型が使えるか確認する。
3. [設計とレビューの方針](principles.ja.md)に沿って、定理の前提と原典が求めることを照らし合わせる。比較相手がある場合は[外部照合の手引き](../Interop/README.ja.md)へ。

[旧 jsonrpc パッケージからの移行](jsonrpc/implementation.ja.md)では従来の import 名を使える。
