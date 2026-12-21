# JSON Schema Draft 2020-12

[Weblib](../../README.ja.md) · [English](README.md) · [設計思想](../principles.ja.md)

**スキーマを一つ固定すると、JSON の値についての命題が一つ決まる。** [Core](https://json-schema.org/draft/2020-12/json-schema-core) は値とスキーマの適用方法を、[Validation](https://json-schema.org/draft/2020-12/json-schema-validation) は型や長さなどの条件を定める。Weblib はこのうち参照を含まない一部を定式化している。

## なぜ空のオブジェクトが通るのか

`{"properties":{"city":false}}` を考える。`city` があればどんな値も拒否する。ところが `{}` は通る。さらに `false` の部分を**どんなスキーマに取り替えても**、空のオブジェクトは通る。

```lean
import JsonSchema
open JsonSchema

example (s : Schema) : (Schema.property "city" s).Satisfies (.obj []) := by
  simp [Schema.Satisfies]
```

[Core §10.3.2.1](https://json-schema.org/draft/2020-12/json-schema-core#section-10.3.2.1) の `properties` が条件を課すのは、スキーマと入力に共通する名前だけだ。名前の存在は [Validation §6.5.3](https://json-schema.org/draft/2020-12/json-schema-validation#section-6.5.3) の `required` が受け持つ。どちらもオブジェクトにだけ作用するので、入力をオブジェクトに限るにはさらに `type` が要る。

## 条文から読む

| 原典 | Lean の定義 | 問い |
| --- | --- | --- |
| [Core §4.2](https://json-schema.org/draft/2020-12/json-schema-core#section-4.2) | [`Value`](../../JsonSchema/Value.lean) と [`Equivalent`](../../JsonSchema/Equality.lean) | 何を同じ値とみなすか |
| [Validation §6](https://json-schema.org/draft/2020-12/json-schema-validation#section-6) | [`Assertion.Holds`](../../JsonSchema/Assertion.lean) | 一つの値にどんな条件を課すか |
| [Core §10](https://json-schema.org/draft/2020-12/json-schema-core#section-10) | [`Schema.Satisfies`](../../JsonSchema/Schema.lean) | どの子にどの条件を適用し、結果をどう組み合わせるか |

`Schema` は正規化済みの条件を表す。たとえば `.allOf []` はすべての値が満たす条件を表現できる。一方、[§10.2.1.1](https://json-schema.org/draft/2020-12/json-schema-core#section-10.2.1.1) で文書中の `allOf` は空でない配列を要求する。`s.Valid` は `{v : Value // s.Satisfies v}` で、スキーマ文書自体の妥当性は別の問いになる。

`Value` の数は `Rat` なので、有限の JSON 数値では書けない `1/3` も表せる。オブジェクトはフィールドのリストで、JSON Schema のデータモデルとの対応を考える際は名前の一意性を仮定する。[JSON の章](../json/README.ja.md)ではテキストから値が得られる条件を証明した。

## どんなスキーマでも区別できない二つの値

```lean
import JsonSchema
open JsonSchema

example (v w : Value) :
    v.Equivalent w ↔ ∀ s : Schema, s.Satisfies v ↔ s.Satisfies w :=
  Value.equivalent_iff
```

[この定理](../../JsonSchema/Invariance.lean)は、値の等しさとスキーマによる観測がちょうど一致することを示す。順方向の要点は、オブジェクトがどれだけ深くにあってもキーの整列が各条件の意味を変えないこと。逆方向には一つのスキーマ `const w` だけで十分だ。`w` 自身が通り、`v` も同じように通るなら、二つの値は等しい。

## 一度検査した値を次の層で使う

```lean
import JsonSchema
open JsonSchema

def cityName : Schema := .allOf [.assertion (.type .string), .assertion (.minLength 1)]
def address := Schema.requiredObject [("city", cityName)]
def profile := Schema.requiredObject [("address", address)]

def city (v : profile.Valid) : cityName.Valid :=
  let a := v.field "address" address (by simp)
  a.field "city" cityName (by simp)
```

[`requiredObject`](../../JsonSchema/Object.lean) は指定したフィールドをすべて必須とする。既定では他のキーも許す。`type`、`required`、`properties`、`additionalProperties` を組み合わせた Lean の関数で、規格のキーワードは増えない。

`field` は宣言したフィールドが入力に存在し、その値が指定した子スキーマを満たすことを利用する。ここで `by simp` が示すのは宣言リストにその項目があることだけ。プロフィールの検査が済んだら、住所にも都市名にも検証器を再実行せずに進める。`lookup_field` は取り出した値が入力にあった値と一致することを保証する。

## 判定器に求めること

[`Conforms`](../../JsonSchema/Conformance.lean) は、すべての `s` と `v` で `test s v = true ↔ s.Satisfies v` を求める。`Conforms.agree` はこの条件を満たす二つの判定関数の一致を、`Conforms.congr` は等価な値に対する判定の一致を保証する。

[参照実装](implementation.ja.md)の [`validate_conforms`](../../implementations/JsonSchemaLean/Correctness.lean) はこの条件の証明だ。インスタンスの読み取りは [別の参照パーサー](../json/implementation.ja.md)と組み合わせて証明できる。既存の CLI の `Lean.Json.parse` とスキーマ文書の正規化にはその証明は及ばない。対応するキーワードと外部検査の結果も参照実装の章にまとめた。

## 次の研究課題

スキーマ文書そのものの意味をどう定め、正規化がその意味を保つことをどう示すか。

1. `$defs` とローカル `$ref` では、参照先を決める規則と評価が停止する根拠を分けたい。まず文書内だけで完結する非循環の参照から始める。現在、検証中のネットワーク取得は一切行わない。
2. [Core §11](https://json-schema.org/draft/2020-12/json-schema-core#section-11) の `unevaluatedProperties` と `unevaluatedItems` には、成功した枝がどの位置を評価したかという情報も要る。既存の合否の定理を保ったまま、結果をどう豊かにできるか。
3. `pattern` と `patternProperties` には正規表現の意味と実行資源の検討が要る。将来の外部入力では、深さや計算量にも上限を設け、制限による中断と不適合を区別したい。
