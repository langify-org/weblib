# JSON · RFC 8259

[ドキュメント](../README.ja.md) · [English](README.md) · [原典](https://www.rfc-editor.org/rfc/rfc8259.html) · [参照パーサー](implementation.ja.md)

JSON を受け取ったとき、文法上は読めても、どの値を採用するか決められないことがある。例えば次の二つのキーは、エスケープを戻すと同じ名前になる。

```json
{"city":"京都","\u0063ity":"奈良"}
```

[§4](https://www.rfc-editor.org/rfc/rfc8259.html#section-4) の文法に合う。ところが `\u0063` は `c` なので、同じ名前が二度現れる。RFC 8259 は名前の一意性を推奨する。[I-JSON §2.3](https://www.rfc-editor.org/rfc/rfc7493.html#section-2.3) では必須になる。

最初から辞書を作ると、判断に必要な情報が失われる。Weblib では一つのテキストからまず一つの木を得る。オブジェクトは出現順のリストで、すべての名前と値を残す。次にその木をどの条件で受け入れるかを決める。

## 木から値へ

[JSON Schema のデータモデル](https://json-schema.org/draft/2020-12/json-schema-core#section-4.2.1)に渡すため、Weblib は重複を拒否し、数を正確な有理数として解釈する。この方針では、どれほど入れ子が深くても、値が得られる条件はちょうど二つだ。

```lean
import JsonSchema.FromText

example (h : JsonText.Text s tree) :
    (∃ v, JsonSchema.InstanceOf s v) ↔ tree.UniqueNames ∧ tree.ScalarStrings :=
  JsonSchema.instance_iff h
```

- [`UniqueNames`](../../Spec/JsonText/Interoperability.lean) は各オブジェクトで、エスケープを解いた名前が一意であること。
- `ScalarStrings` はすべての名前と文字列を Unicode スカラー値の列に戻せること。たとえば `"\uDEAD"` は文法を満たすが、この条件を満たさない。

[都市名の証明](../../examples/Json/City.lean)は同じフィールドを使って三つの判断を区別する。

| テキスト | 文法に合う | この方針で値が得られる | 一文字以上の都市名を要求する |
| --- | --- | --- | --- |
| `{"city":}` | いいえ | — | — |
| 冒頭の例 | はい | いいえ | — |
| `{"city":""}` | はい | はい | 不適合 |

## どこまで書き方を変えられるか

`[1,"𝄞"]` と `[ 1.0e+0, "\uD834\uDD1E" ]` は、数値の表記、空白、補助平面の文字の書き方が違う。どの正規化済みスキーマでも合否は一致する。[この例の証明](../../examples/Json/Equality.lean)には次の一般定理を使う。

```lean
import JsonSchema.FromText
open JsonSchema

example (a : InstanceOf s v) (b : InstanceOf t w) :
    v.Equivalent w ↔ ∀ schema : Schema, schema.AcceptsText s ↔ schema.AcceptsText t :=
  a.equivalent_iff b
```

[順方向](../../Spec/JsonSchema/FromText.lean)は等価な値を区別できないこと。逆方向は、値が異なれば `const` を使って区別できること。両方の入力から値を得られるという前提が重要になる。

## どの値にテキストが存在するか

[`representable`](../../Spec/JsonText/Representation.lean) は、重複した名前や単独のサロゲートを含め、文法上のすべての木にテキストがあると示す。`encoder_exists` は選択公理を使った存在証明で、具体的な出力手順は定めない。

値に変換すると、今度は表現先の型が効いてくる。[`number_instance_iff`](../../Spec/JsonSchema/FromText.lean) によると、JSON テキストを持つ有理数は、整数 `m` と自然数 `k` で `m / 10^k` と書けるものにちょうど一致する。たとえば `1/8` は書けるが `1/3` は書けない。

数やオブジェクトをどう格納しても、両者が値を得られるテキストの範囲は一致する。[`Model.same_domain`](../../Spec/JsonText/Model.lean) を使えば一行で証明できる。

```lean
import Weblib

example (s : String) :
    (∃ v, JsonSchema.InstanceOf s v) ↔ ∃ j, JsonRpc.model.Denotes s j :=
  JsonSchema.model.same_domain JsonRpc.model
```

## 条文から Lean へ

| [RFC 8259](https://www.rfc-editor.org/rfc/rfc8259.html) | 何を読むか |
| --- | --- |
| [§§2–3](https://www.rfc-editor.org/rfc/rfc8259.html#section-2) | [`Token.next`](../../Spec/JsonText/Token.lean) が許す空白は四種類。[`Text`](../../Spec/JsonText/Grammar.lean) はトップレベルのスカラーも含め、値一つで入力を使い切る |
| [§§4–5](https://www.rfc-editor.org/rfc/rfc8259.html#section-4) | `Reads`、`Members`、`Elements` がオブジェクトと配列を定める。[`Text.unique`](../../Spec/JsonText/Uniqueness.lean) は同じ入力が決める木の一意性を示す |
| [§6](https://www.rfc-editor.org/rfc/rfc8259.html#section-6) | [`Number.read`](../../Spec/JsonText/Number.lean) は符号、仮数、十進の指数を保持。正確な数値への展開は `exactValue` で行う |
| [§§7–8](https://www.rfc-editor.org/rfc/rfc8259.html#section-7) | [`Units.decode_iff`](../../Spec/JsonText/Unicode.lean) は変換に成功する UTF-16 列と文字列の対応を示す。[`Wire`](../../Spec/JsonText/Wire.lean) は UTF-8 での交換を表す。先頭の BOM を許容する受信側の扱いは `WithBOM` に分けた |
| [§§9–10](https://www.rfc-editor.org/rfc/rfc8259.html#section-9) | [`AcceptsWithin` と `Generates`](../../Spec/JsonText/Conformance.lean) は宣言した範囲内での受理義務と出力の文法を表す。拡張も上限もない `ExactParser` と意味を保つ `Encodes` には往復の定理がある |

## 検証の境界と先行研究

原典の ABNF と Lean の対応は人が照合する。特に字句規則は関数で定義し、[参照パーサー](implementation.ja.md)と共有している。[UTF-8 の章](../standards/addresses.ja.md)では RFC 3629 のバイト文法と Lean の符号化・判定の同値を示した。`AcceptsWithin` に与えた範囲が規格上許される制限かどうかも個別に吟味する。I-JSON 全体、メディア型登録、実行資源の保証は扱っていない。

[スキーマ文書と入力](../jsonschema/document.ja.md)も [RPC の要求と応答](../jsonrpc/README.ja.md)も、この文法から出発する。既存の CLI で使う `Lean.Json.parse` とこの文法の対応、スキーマ文書の正規化の正しさは未証明。

[faenuccio/lean_json_verif の条文対応表](https://github.com/faenuccio/lean_json_verif/blob/b349185dcb35f2e038c7ef6e9539cec9d0be047e/json_spec/RFC8259-COVERAGE.md)は、原文と著者の解釈を照合する参考になる。[scidonia/jsonspec](https://github.com/scidonia/jsonspec/tree/2215d2120ef8cca18ecfc0ca6ad213f0c0eb6380) は入力の位置と資源上限を扱う別の定式化。どちらも外部の先行研究で、現時点の Weblib に依存として加えていない。
