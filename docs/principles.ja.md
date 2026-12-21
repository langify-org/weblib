# Weblib の設計と証明の読み方

[Weblib](../README.ja.md) · [English](principles.md) · [ガイド](README.ja.md)

Weblib の基本単位は **規格の一節を表す定義とそこから導ける定理** です。たとえば JSON Schema における値の等しさは、どの検証器を使うか決める前に調べられます。

## 仕様だけで答えられること

`{"a":1,"b":2}` と `{"b":2,"a":1}` はキーの順序が違います。JSON Schema の値としては等価です。この違いを見分けるスキーマはあるでしょうか。

```lean
import JsonSchema
open JsonSchema

example (v w : Value) (h : v.Equivalent w) (s : Schema) :
    s.Satisfies v ↔ s.Satisfies w :=
  Value.equivalent_iff.mp h s
```

この `Schema` は参照を含まない形に整理した条件です。その範囲では、どんな条件 `s` を選んでも等価な値の合否は一致します。

[`Value.equivalent_iff`](../Spec/JsonSchema/Invariance.lean) は逆向きも示します。二つの値が等価でなければ、片方を `const` に指定するだけで区別できます。[値の等価性](../Spec/JsonSchema/Equality.lean)と[スキーマの意味](../Spec/JsonSchema/Schema.lean)を別々に定義した上で、両者がどこまで同じ違いを捉えているかを確かめた例です。

## 判定器を加えると何を証明する必要があるか

[`Conforms test`](../Spec/JsonSchema/Conformance.lean) は関数 `test` に次の条件を課します。

```lean
import JsonSchema
open JsonSchema

example (test : Schema → Value → Bool) :
    Conforms test ↔ ∀ s v, test s v = true ↔ s.Satisfies v :=
  Iff.rfl
```

この例の `Iff.rfl` は定義を展開しただけです。具体的な関数については次の両方向を示す必要があります。

1. 判定器が受け入れた値は条件を満たす
2. 条件を満たす値を判定器は必ず受け入れる

常に `false` を返す関数でも 1 は満たせます。2 まで示した具体例が参照実装の [`Schema.validate_conforms`](../Impl/JsonSchemaLean/Correctness.lean) です。同じ条件を満たす関数どうしの一致は `Conforms.agree` から従います。

ここで入力の型は `Schema` と `Value` です。[CLI](jsonschema/implementation.ja.md) が文字列からこの二つを作る処理には別の証明が要ります。

## 規格が許す選択を残す

JSON-RPC のバッチに同じ ID の要求が 2 件あれば応答も 2 件必要です。[§6](https://www.jsonrpc.org/specification#batch) は順番を自由にしています。集合では重複が消え、リストの等式では順番まで決まります。そこで規格の定義には順列を使います。

| 場所 | バッチの例 |
| --- | --- |
| [Spec](../Spec/JsonRpc/) | [`Protocol.Batch`](../Spec/JsonRpc/Batch/Defs.lean) が許す応答と [`Batch.ids`](../Spec/JsonRpc/Batch/Permutation.lean) が保証する ID の出現回数 |
| [Impl](../Impl/JsonRpcLean/) | [入力順に処理するサーバー](../Impl/JsonRpcLean/Server/Dispatch.lean)と[その応答が許されることの証明](../Impl/JsonRpcLean/Conformance.lean) |
| [Interop](../Interop/JsonRpc/) | 生成したバッチについて、逐次サーバーの応答を[独立に書いた状態遷移モデル](../Interop/JsonRpc/store.mjs)と比較 |

新しい章は Spec だけで始められます。規格で決まる[エスケープ](../Spec/JsonPointer/Token.lean)のような計算もここに置けます。実装や照合を用意したときに対応するディレクトリを加えます。

## レビューと検査

1. **原典を読む**　版と節を確認し、必須条件と推奨を区別します。たとえば [JSON](json/README.ja.md) での名前の一意性は受信方針に関わります。
2. **定理の型を読む**　何が仮定か、どんな入力を除外したかを確認します。[Ping](../examples/JsonRpc/Ping.lean) のように実装から独立した契約があるかも重要です。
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

- `lake test -- spec` は [Weblib](../Weblib.lean) と Spec の各モジュールを監査します。直接の依存先を仕様と Lean 同梱の `Init`・`Std`・`Lean` に限ります。
- `lake test -- proofs` は [監査対象](../tools/AuditAll.lean)に Impl と Greeting を加え、任意の Mathlib 連携を除く実例も Lean で検査します。

[公理の監査](../tools/WeblibAudit.lean)は両方で行います。対象の宣言から推移的に使える公理は `propext`、`Classical.choice`、`Quot.sound` の 3 つです。Lean カーネルが検査するのは定義からの証明です。原文をその定義に移した判断は人が確認します。
