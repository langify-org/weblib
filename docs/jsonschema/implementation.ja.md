# JSON Schema の参照実装

[ドキュメント](../README.ja.md) · [仕様](README.ja.md) · [English](implementation.md)

`validate` は JSON で書いたスキーマを Lean の `Schema` に変換し、同じ条件で複数の値を判定する。

リポジトリのルートで実行する。Lean で直接参照実装を使う場合は、先に `lake build JsonSchemaDecide` を実行する。

## 「都市名が一文字以上」を書く

```sh
lake exe validate <<'JSON'
{"schema":{"properties":{"city":{"minLength":1}}},"instances":[{},{"city":5},0,{"city":""}]}
{"schema":{"type":"object","properties":{"city":{"type":"string","minLength":1}},"required":["city"],"additionalProperties":false},"instances":[{"city":"Tokyo"},{"city":""},{},{"city":"Paris","x":false},{"city":1}]}
JSON
```

```text
{"valid":[true,true,true,false]}
{"valid":[true,false,false,false,false]}
```

一行目の `properties` はオブジェクトに `city` があるときだけ働き、`minLength` は文字列にだけ働く。だから最初の三つが通る。二行目はさらに次の四つを要求する。

| 条件 | 役割 |
| --- | --- |
| 外側の `type: object` | 入力全体をオブジェクトに限る |
| `required: ["city"]` | `city` の存在を求める |
| 内側の `type: string` | 値を文字列に限る |
| `additionalProperties: false` | 同じスキーマオブジェクトで宣言した名前以外を拒否する |

[コマンド](../../examples/JsonSchema/Validate.lean)は一行に一文書を読み、行ごとにスキーマを一度変換して各値を検査する。`schema` と `instances` は実験用の入出力形式。

## CLI が扱うキーワード

`Draft202012.ofJson` は真偽値とオブジェクトのスキーマを受け取る。`$schema` は省略するか `https://json-schema.org/draft/2020-12/schema` を指定する。以下は [Validation §6](https://json-schema.org/draft/2020-12/json-schema-validation#section-6) と Core のうち現在扱えるもの。

| 対象 | キーワード |
| --- | --- |
| 全般 | `type`（配列も可）、`enum`、`const` |
| 数・文字列 | `minimum`、`maximum`、`exclusiveMinimum`、`exclusiveMaximum`、`multipleOf`、`minLength`、`maxLength` |
| 配列 | `prefixItems`、`items`、`contains`、`minContains`、`maxContains`、`minItems`、`maxItems`、`uniqueItems` |
| オブジェクト | `properties`、`required`、`additionalProperties`、`propertyNames`、`dependentRequired`、`dependentSchemas`、`minProperties`、`maxProperties` |
| 組み合わせ | `allOf`、`anyOf`、`oneOf`、`not`、`if`、`then`、`else` |

`title`、`description`、`default`、`examples`、`readOnly`、`writeOnly`、`deprecated`、`$comment`、`format`、`contentEncoding`、`contentMediaType` を認識する。インスタンスの合否に影響させず、注釈の収集や既定値の挿入は行わない。

| スキーマや数値の例 | CLI の扱い |
| --- | --- |
| `false` | 有効なスキーマ。すべての値を拒否する |
| `{"multipleOf":0}` | `invalid`。キーワードの引数に誤りがある |
| `{"anyOf":[true,{"$ref":"#"}]}` | `unsupported`。結果を返す前に未対応の機能を報告する |
| 十進数のスケールが 100000 を超える | 値の変換を中断する。スキーマ側では `resource` |

この CLI は未知のキーワードも `unsupported` にする。これは対応範囲を利用者に知らせる Weblib 側の判断。[Core §4.3](https://json-schema.org/draft/2020-12/json-schema-core#section-4.3) には未知の語を注釈として扱う規則があり、未対応の文書が規格違反とは限らない。メタスキーマによる文書全体の妥当性検査も未実装。

## スキーマの正規化

- [Core §4.2.2](https://json-schema.org/draft/2020-12/json-schema-core#section-4.2.2) の等しさでは、数は数学的な値で比較し、配列の順序は保ち、オブジェクトのキー順は無視する。[変換](../../Decide/JsonSchemaDecide/Value.lean)は十進数を有理数にする。`1` と `1.0` は同じ整数で、`multipleOf` に二進浮動小数点の近似は入らない。`equivalent_of_perm` は重複のないキーを並べ替えても等しいことを示す。Lean で直接 `.obj` を書くときもキーは一意とする。
- [Core §10](https://json-schema.org/draft/2020-12/json-schema-core#section-10) では同じオブジェクト内のキーワード同士が影響する。[変換器](../../Decide/JsonSchemaDecide/Compile.lean)は `items` に `prefixItems` の長さを、`additionalProperties` にその場の `properties` のキーを渡す。`allOf` の別の枝にある宣言は混ぜない。
- 同じ JSON オブジェクトでも、`properties` の各値は子スキーマで、`const` や `default` の値はデータ。この違いを [`position`](../../Spec/JsonSchema/Document/Syntax.lean) に集めている。

## 正規化後の判定と証明

```lean
import JsonSchemaDecide
open JsonSchema

example : Conforms Schema.validate := Schema.validate_conforms

def nonempty : Schema :=
  .allOf [.assertion (.type .string), .assertion (.minLength 1)]

#eval nonempty.validate (.str "京")  -- true
#eval nonempty.validate (.num 1)    -- false

example (v : Value) : nonempty.validate v = true ↔ nonempty.Satisfies v :=
  nonempty.validate_iff v

example (v : nonempty.Valid) : nonempty.Satisfies v.val := v.property
```

| 役割 | 読む場所 |
| --- | --- |
| 値と等しさ | [`Value`](../../Spec/JsonSchema/Value.lean) と [`Equivalent`](../../Spec/JsonSchema/Equality.lean) |
| 値に直接課す条件 | [`Assertion.Holds`](../../Spec/JsonSchema/Assertion.lean) |
| 条件の組み合わせと子への適用 | [`Schema.Satisfies`](../../Spec/JsonSchema/Schema.lean) |
| 実行する判定 | [`Schema.validate`](../../Decide/JsonSchemaDecide/Validate.lean) |
| 判定と命題の同値、証拠の取り出し | [`validate_iff` と `check_iff`](../../Decide/JsonSchemaDecide/Correctness.lean) |

任意の正規化済みスキーマ `s` と値 `v` について、`s.validate v = true ↔ s.Satisfies v`。単独の条件は決定可能な述語として定義し、実装では `decide` で判定する。再帰的な組み合わせは命題と実行手順を別々に書き、同値を証明する。たとえば `oneOf` は成功した位置を数えるので `[true, true]` はどの値も通さない。

`s.check v : Option s.Valid` が成功すると、同じ値と証明を受け取れる。[挨拶の例](../../examples/Greeting.lean)の `Greeting.hasName` は、これを「一文字以上の名前が存在する」というアプリケーションの事実に変換する。

| 段階 | 関数 | 証明の範囲 |
| --- | --- | --- |
| テキストと値の変換 | `Lean.Json.parse`, [`Value.ofJson`](../../Decide/JsonSchemaDecide/Value.lean) | 文法や受信方針との一致は未証明 |
| スキーマの正規化 | [`Draft202012.compile`](../../Decide/JsonSchemaDecide/Compile.lean) | [`Normalizes`](../../Spec/JsonSchema/Document.lean) が要求する意味の保存は未証明 |
| 値の判定 | `Schema.validate` | [`validate_iff`](../../Decide/JsonSchemaDecide/Correctness.lean) が `Satisfies` との同値を証明 |

[文書評価との比較と未対応の範囲](../../Interop/README.ja.md)
