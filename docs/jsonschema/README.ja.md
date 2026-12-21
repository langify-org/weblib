# JSON Schema Draft 2020-12

[ドキュメント](../README.ja.md) · [English](README.md) · [設計思想](../principles.ja.md)

JSON Schema は、JSON にどの項目が必要か、値がどんな条件を満たすべきかを JSON で書くための規格だ。

## なぜ空のオブジェクトが通るのか

`{"properties":{"city":false}}` を考える。`city` があればどんな値も拒否する。ところが `{}` は通る。さらに `false` の部分を**どんなスキーマに取り替えても**、空のオブジェクトは通る。

`city` に文字列を必須とするなら、`{"type":"object","required":["city"],"properties":{"city":{"type":"string"}}}` と書く。次は `city` の条件を任意の `s` として、空のオブジェクトが通ることを示す。

```lean
import JsonSchema
open JsonSchema

example (s : Schema) : (Schema.property "city" s).Satisfies (.obj []) := by
  simp [Schema.Satisfies]
```

[Core §10.3.2.1](https://json-schema.org/draft/2020-12/json-schema-core#section-10.3.2.1) の `properties` が条件を課すのは、スキーマと入力に共通する名前だけだ。名前の存在は [Validation §6.5.3](https://json-schema.org/draft/2020-12/json-schema-validation#section-6.5.3) の `required` が受け持つ。どちらもオブジェクトにだけ作用するので、入力をオブジェクトに限るにはさらに `type` が要る。

## 二つの使い方

**スキーマを一つ固定すると、JSON の値についての命題が一つ決まる。** [Core](https://json-schema.org/draft/2020-12/json-schema-core) は値とスキーマの適用方法を、[Validation](https://json-schema.org/draft/2020-12/json-schema-validation) は型や長さなどの条件を定める。

- 手元に二つの JSON テキストがあるなら、[文書と入力の関係](document.ja.md)から読む。`Draft202012.Judgment` は参照や評価済みの位置も扱う。
- Lean の値に条件を課したいなら、この章の `Schema.Satisfies` を使う。正規化済みの条件には参照がなく、すべての値について合否が決まる。

## 条文から読む

| 原典 | Lean の定義 | 問い |
| --- | --- | --- |
| [Core §4.2](https://json-schema.org/draft/2020-12/json-schema-core#section-4.2) | [`Value`](../../Spec/JsonSchema/Value.lean) と [`Equivalent`](../../Spec/JsonSchema/Equality.lean) | 何を同じ値とみなすか |
| [Validation §6](https://json-schema.org/draft/2020-12/json-schema-validation#section-6) | [`Assertion.Holds`](../../Spec/JsonSchema/Assertion.lean) | 一つの値にどんな条件を課すか |
| [Core §10](https://json-schema.org/draft/2020-12/json-schema-core#section-10) | [`Schema.Satisfies`](../../Spec/JsonSchema/Schema.lean) | どの子にどの条件を適用し、結果をどう組み合わせるか |

`Schema` は正規化済みの条件を表す。たとえば `.allOf []` はすべての値が満たす条件を表現できる。一方、[§10.2.1.1](https://json-schema.org/draft/2020-12/json-schema-core#section-10.2.1.1) で文書中の `allOf` は空でない配列を要求する。`s.Valid` は `{v : Value // s.Satisfies v}` で、スキーマ文書自体の妥当性は別の問いになる。

`Value` の数は `Rat` なので、有限の JSON 数値では書けない `1/3` も表せる。オブジェクトはフィールドのリストで、JSON Schema のデータモデルとの対応を考える際は名前の一意性を仮定する。[JSON の章](../json/README.ja.md)ではテキストから値が得られる条件を証明した。

## 正規化済みのどのスキーマでも区別できない二つの値

```lean
import JsonSchema
open JsonSchema

example (v w : Value) :
    v.Equivalent w ↔ ∀ s : Schema, s.Satisfies v ↔ s.Satisfies w :=
  Value.equivalent_iff
```

[この定理](../../Spec/JsonSchema/Invariance.lean)は、値の等しさとスキーマによる観測がちょうど一致することを示す。順方向の要点は、オブジェクトがどれだけ深くにあってもキーの整列が各条件の意味を変えないこと。逆方向には一つのスキーマ `const w` だけで十分だ。`w` 自身が通り、`v` も同じように通るなら、二つの値は等しい。

ここで「正規化済み」とは、検査する条件を参照のない形に整理したことを指す。この性質はテキストにも広げられる。例えば `1` と `1.0` は同じ数を表す。[`acceptsText_iff_const`](../../Spec/JsonSchema/FromText.lean) は、二つの入力を区別できる正規化済みスキーマがあれば、ある値一つを指定する `const` だけでも区別できることを示す。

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

[`requiredObject`](../../Spec/JsonSchema/Object.lean) は指定したフィールドをすべて必須とする。既定では他のキーも許す。`type`、`required`、`properties`、`additionalProperties` を組み合わせた Lean の関数で、規格のキーワードは増えない。

`field` は宣言したフィールドが入力に存在し、その値が指定した子スキーマを満たすことを利用する。ここで `by simp` が示すのは宣言リストにその項目があることだけ。プロフィールの検査が済んだら、住所にも都市名にも検証器を再実行せずに進める。`lookup_field` は取り出した値が入力にあった値と一致することを保証する。

## 判定器に求めること

[`Conforms`](../../Spec/JsonSchema/Conformance.lean) は、すべての `s` と `v` で `test s v = true ↔ s.Satisfies v` を求める。`Conforms.agree` はこの条件を満たす二つの判定関数の一致を、`Conforms.congr` は等価な値に対する判定の一致を保証する。

[参照実装](implementation.ja.md)の [`validate_conforms`](../../Impl/JsonSchemaLean/Correctness.lean) はこの条件の証明だ。インスタンスの読み取りは [別の参照パーサー](../json/implementation.ja.md)と組み合わせて証明できる。既存の CLI の `Lean.Json.parse` とスキーマ文書の正規化にはその証明は及ばない。対応するキーワードと外部検査の結果も参照実装の章にまとめた。

## 正規化の前に何を証明するか

[文書の意味](document.ja.md)は `$ref` の参照先や成功した枝が検査した位置を含む。[`Normalizes`](../../Spec/JsonSchema/Document.lean) は、文書をこの章の `Schema` に置き換える条件を明示する。すべての入力値で文書の判定が存在し、合否が一致することだ。`Normalizes.correct` はその証明を使ってテキストの判定を導く。

残る問いの一つは、どんな再帰参照なら、必ず判定が存在すると言えるか。[自分自身だけを参照する文書](../../examples/JsonSchema/References.lean)では、どんな入力にも有限の判定が存在しない。子の値へ降りる再帰を扱うには、参照のたびに何が小さくなるかを調べる必要がある。
