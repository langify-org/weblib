# JSON Schema Draft 2020-12

[ドキュメント](../README.ja.md) · [English](README.md) · [設計思想](../principles.ja.md) · [文書の評価](document.ja.md) · [参照実装](implementation.ja.md)

JSON Schema は JSON の値に課す条件を JSON で記述する規格だ。たとえば「都市名 `city` を必須にする」という一つの要件にも、いくつかの独立した条件が含まれる。

## フィールドの有無と値の型

```json
{
  "type": "object",
  "required": ["city"],
  "properties": {"city": {"type": "string"}}
}
```

| 入力 | 判定 | 理由 |
| --- | --- | --- |
| `{"city":"京都"}` | 適合 | すべての条件を満たす |
| `{}` | 不適合 | `required` が `city` を要求する |
| `{"city":5}` | 不適合 | `properties` で指定した `type` が文字列を要求する |
| `0` | 不適合 | 外側の `type` がオブジェクトを要求する |

[Core §10.3.2.1](https://json-schema.org/draft/2020-12/json-schema-core#section-10.3.2.1) の `properties` が条件を課すのは、スキーマと入力に共通する名前だけだ。名前の存在は [Validation §6.5.3](https://json-schema.org/draft/2020-12/json-schema-validation#section-6.5.3) の `required` が受け持つ。どちらもオブジェクトにだけ作用するので、入力をオブジェクトに限るにはさらに `type` が要る。

このうち `properties` だけを取り出すと、`city` にどんな条件 `s` を課しても空のオブジェクトは通る。

```lean
import JsonSchema
open JsonSchema

example (s : Schema) : (Schema.property "city" s).Satisfies (.obj []) := by
  simp [Schema.Satisfies]
```

`.obj []` は空のオブジェクト、`Schema.property` は 1 フィールドへの条件を表す。`s` を、どんな値も拒否する条件にしてもこの証明は成り立つ。

## 文書と値を分けて読む

- **スキーマ文書を読む**　[`Draft202012.Judgment`](document.ja.md) はスキーマと入力の二つのテキストを扱う。`$ref` の参照先や評価した位置が必要になる。判定が存在しない場合もある。
- **Lean の値に条件を課す**　[`Schema.Satisfies`](../../Spec/JsonSchema/Schema.lean) は参照を含まない形に整理した条件と値の関係だ。これを以下では「正規化済み」と呼ぶ。すべての値について合否が決まる。

| 原典 | Lean の定義 | 問い |
| --- | --- | --- |
| [Core §4.2](https://json-schema.org/draft/2020-12/json-schema-core#section-4.2) | [`Value`](../../Spec/JsonSchema/Value.lean) と [`Equivalent`](../../Spec/JsonSchema/Equality.lean) | 何を同じ値とみなすか |
| [Validation §6](https://json-schema.org/draft/2020-12/json-schema-validation#section-6) | [`Assertion.Holds`](../../Spec/JsonSchema/Assertion.lean) | 一つの値にどんな条件を課すか |
| [Core §10](https://json-schema.org/draft/2020-12/json-schema-core#section-10) | [`Schema.Satisfies`](../../Spec/JsonSchema/Schema.lean) | どの子にどの条件を適用し、結果をどう組み合わせるか |

`Schema` は正規化済みの条件を表す。たとえば `.allOf []` はすべての値が満たす条件を表現できる。一方、[§10.2.1.1](https://json-schema.org/draft/2020-12/json-schema-core#section-10.2.1.1) で文書中の `allOf` は空でない配列を要求する。`s.Valid` は `{v : Value // s.Satisfies v}` で、スキーマ文書自体の妥当性は別の問いになる。

`Value` の数は `Rat` なので、有限の JSON 数値では書けない `1/3` も表せる。オブジェクトはフィールドのリストで、JSON Schema のデータモデルとの対応を考える際は名前の一意性を仮定する。[JSON の章](../json/README.ja.md)ではテキストから値が得られる条件を証明した。

## 検査済みのプロフィールから都市名を取り出す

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

## スキーマで区別できる値

```lean
import JsonSchema
open JsonSchema

example (v w : Value) :
    v.Equivalent w ↔ ∀ s : Schema, s.Satisfies v ↔ s.Satisfies w :=
  Value.equivalent_iff
```

[この定理](../../Spec/JsonSchema/Invariance.lean)は、値の等しさとスキーマによる観測がちょうど一致することを示す。順方向の要点は、オブジェクトがどれだけ深くにあってもキーの整列が各条件の意味を変えないこと。逆方向には一つのスキーマ `const w` だけで十分だ。`w` 自身が通り、`v` も同じように通るなら、二つの値は等しい。

この性質はテキストにも広げられる。例えば `1` と `1.0` は同じ数を表す。[`acceptsText_iff_const`](../../Spec/JsonSchema/FromText.lean) は、二つの入力を区別できる正規化済みスキーマがあれば、ある値一つを指定する `const` だけでも区別できることを示す。

## 判定器に求めること

[`Conforms`](../../Spec/JsonSchema/Conformance.lean) は、すべての `s` と `v` で `test s v = true ↔ s.Satisfies v` を求める。`Conforms.agree` はこの条件を満たす二つの判定関数の一致を、`Conforms.congr` は等価な値に対する判定の一致を保証する。

[参照実装](implementation.ja.md)の [`validate_conforms`](../../Impl/JsonSchemaLean/Correctness.lean) はこの条件の証明だ。インスタンスの読み取りは [別の参照パーサー](../json/implementation.ja.md)と組み合わせて証明できる。既存の CLI の `Lean.Json.parse` とスキーマ文書の正規化にはその証明は及ばない。対応するキーワードと外部検査の結果も参照実装の章にまとめた。

## 正規化の前に何を証明するか

[文書の意味](document.ja.md)は `$ref` の参照先や成功した枝が検査した位置を含む。[`Normalizes`](../../Spec/JsonSchema/Document.lean) は、文書をこの章の `Schema` に置き換える条件を明示する。すべての入力値で文書の判定が存在し、合否が一致することだ。`Normalizes.correct` はその証明を使ってテキストの判定を導く。

たとえば `{"$ref":"#"}` だけの文書は、[ローカルな環境の例](../../examples/JsonSchema/References.lean)でどの入力にも有限の判定が存在しない。この文書を全入力で合否の決まる `Schema` に置き換えると、判定がないという情報を失う。
