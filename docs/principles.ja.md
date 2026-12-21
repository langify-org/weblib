# 設計方針

[Weblib](../README.ja.md) · [English](principles.md) · [ガイド](README.ja.md)

Weblib では規格の条文を Lean の定義に移し、その定義から従う性質を定理として残します。ある規格を理解するために、その規格を実装したプログラムの詳細まで読む必要がないようにするためです。

## 定義どうしの関係

JSON Schema には「二つの値が等しい」と「値がスキーマを満たす」という二つの概念があります。前者は[値の構造](../Spec/JsonSchema/Equality.lean)から、後者は[各キーワードの意味](../Spec/JsonSchema/Schema.lean)から定めます。

[`Value.equivalent_iff`](../Spec/JsonSchema/Invariance.lean) はこの二つを結びます。正規化済みのどのスキーマでも合否が一致することと、二つの値が等価であることは同値です。片方の値だけを受け入れるスキーマが存在するなら、`const` 一つでも区別できます。

## 規格が許す選択

JSON-RPC のバッチに同じ ID の要求が 2 件あれば応答も 2 件必要です。[§6](https://www.jsonrpc.org/specification#batch) は順番を自由にしています。集合では重複が消え、リストの等式では順番まで決まります。そこで規格の定義には順列を使います。

## 仕様と実装の関係

実装の正しさを述べるときは、対象の関数と入力の範囲を明示します。たとえば JSON Schema の判定器には、受理した値が条件を満たすことと、条件を満たす値を必ず受理することの両方を求めます。

```lean
import JsonSchema
open JsonSchema

example (test : Schema → Value → Bool) :
    Conforms test ↔ ∀ s v, test s v = true ↔ s.Satisfies v :=
  Iff.rfl
```

ここで対象にしているのは正規化済みの `Schema` と `Value` です。テキストの読み取りや文書の正規化にはそれぞれ別の条件があります。[参照実装](jsonschema/implementation.ja.md)では各段階の証明範囲を示しています。

## リポジトリの構成

JSON-RPC のバッチ処理を例に、各ディレクトリの役割を示します。

| 場所 | バッチの例 |
| --- | --- |
| [Spec](../Spec/JsonRpc/) | [`Protocol.Batch`](../Spec/JsonRpc/Batch/Defs.lean) が許す応答と [`Batch.ids`](../Spec/JsonRpc/Batch/Permutation.lean) が保証する ID の出現回数 |
| [Impl](../Impl/JsonRpcLean/) | [入力順に処理するサーバー](../Impl/JsonRpcLean/Server/Dispatch.lean)と[その応答が許されることの証明](../Impl/JsonRpcLean/Conformance.lean) |
| [Interop](../Interop/JsonRpc/) | 生成したバッチについて、逐次サーバーの応答を[独立に書いた状態遷移モデル](../Interop/JsonRpc/store.mjs)と比較 |

新しい章は Spec だけで始められます。規格で決まる[エスケープ](../Spec/JsonPointer/Token.lean)のような計算もここに置けます。実装や照合を用意したときに対応するディレクトリを加えます。

[定理のレビューと公理の監査](../CONTRIBUTING.ja.md)
