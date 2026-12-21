# JSON Schema Draft 2020-12

[Weblib](../../README.ja.md) · [English](README.md) · [設計思想](../principles.ja.md)

**スキーマを一つ固定すると、JSON の値についての命題が一つ決まる。** [Core](https://json-schema.org/draft/2020-12/json-schema-core) は値とスキーマの適用方法を、[Validation](https://json-schema.org/draft/2020-12/json-schema-validation) は型や長さなどの条件を定める。Weblib はこのうち参照を含まない一部を定式化している。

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

## Lean で何を証明したか

```lean
import JsonSchemaLean
open JsonSchema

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
| 値と等しさ | [`Value`](../../JsonSchema/Value.lean) と [`Equivalent`](../../JsonSchema/Equality.lean) |
| 値に直接課す条件 | [`Assertion.Holds`](../../JsonSchema/Assertion.lean) |
| 条件の組み合わせと子への適用 | [`Schema.Satisfies`](../../JsonSchema/Schema.lean) |
| 実行する判定 | [`Schema.validate`](../../implementations/JsonSchemaLean/Validate.lean) |
| 判定と命題の同値、証拠の取り出し | [`validate_iff` と `check_iff`](../../implementations/JsonSchemaLean/Correctness.lean) |

任意の正規化済みスキーマ `s` と値 `v` について、`s.validate v = true ↔ s.Satisfies v`。単独の条件は決定可能な述語として定義し、実装では `decide` で判定する。再帰的な組み合わせは命題と実行手順を別々に書き、同値を証明する。たとえば `oneOf` は成功した位置を数えるので `[true, true]` はどの値も通さない。

`s.check v : Option s.Valid` が成功すると、同じ値と証明を受け取れる。[挨拶の例](../../examples/Greeting.lean)の `Greeting.hasName` は、これを「一文字以上の名前が存在する」というアプリケーションの事実に変換する。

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

## 何を正規化するか

- [Core §4.2.2](https://json-schema.org/draft/2020-12/json-schema-core#section-4.2.2) の等しさでは、数は数学的な値で比較し、配列の順序は保ち、オブジェクトのキー順は無視する。[変換](../../implementations/JsonSchemaLean/Value.lean)は十進数を有理数にする。`1` と `1.0` は同じ整数で、`multipleOf` に二進浮動小数点の近似は入らない。`equivalent_of_perm` は重複のないキーを並べ替えても等しいことを示す。Lean で直接 `.obj` を書くときもキーは一意とする。
- [Core §10](https://json-schema.org/draft/2020-12/json-schema-core#section-10) では同じオブジェクト内のキーワード同士が影響する。[変換器](../../implementations/JsonSchemaLean/Compile.lean)は `items` に `prefixItems` の長さを、`additionalProperties` にその場の `properties` のキーを渡す。`allOf` の別の枝にある宣言は混ぜない。
- 同じ JSON オブジェクトでも、`properties` の各値は子スキーマで、`const` や `default` の値はデータ。この違いを `position` に集めている。

## どんなスキーマでも区別できない二つの値

```lean
import JsonSchema
open JsonSchema

example (v w : Value) :
    v.Equivalent w ↔ ∀ s : Schema, s.Satisfies v ↔ s.Satisfies w :=
  Value.equivalent_iff
```

[この定理](../../JsonSchema/Invariance.lean)は、値の等しさとスキーマによる観測がちょうど一致することを示す。順方向の要点は、オブジェクトがどれだけ深くにあってもキーの整列が各条件の意味を変えないこと。逆方向には一つのスキーマ `const w` だけで十分だ。`w` 自身が通り、`v` も同じように通るなら、二つの値は等しい。[`validate_congr`](../../implementations/JsonSchemaLean/Correctness.lean) を通して実際の判定にもこの性質が届く。

## 実装範囲

`Draft202012.ofJson` は真偽値とオブジェクトのスキーマを受け取る。`$schema` は省略するか `https://json-schema.org/draft/2020-12/schema` を指定する。以下は [Validation §6](https://json-schema.org/draft/2020-12/json-schema-validation#section-6) と Core のうち現在扱えるもの。

| 対象 | キーワード |
| --- | --- |
| 全般 | `type`（配列も可）、`enum`、`const` |
| 数・文字列 | `minimum`、`maximum`、`exclusiveMinimum`、`exclusiveMaximum`、`multipleOf`、`minLength`、`maxLength` |
| 配列 | `prefixItems`、`items`、`contains`、`minContains`、`maxContains`、`minItems`、`maxItems`、`uniqueItems` |
| オブジェクト | `properties`、`required`、`additionalProperties`、`propertyNames`、`dependentRequired`、`dependentSchemas`、`minProperties`、`maxProperties` |
| 組み合わせ | `allOf`、`anyOf`、`oneOf`、`not`、`if`、`then`、`else` |

`title`、`description`、`default`、`examples`、`readOnly`、`writeOnly`、`deprecated`、`$comment`、`format`、`contentEncoding`、`contentMediaType` を認識する。インスタンスの合否に影響させず、注釈の収集や既定値の挿入は行わない。

| 例 | 意味 |
| --- | --- |
| `false` | 有効なスキーマ。すべての値を拒否する |
| `{"multipleOf":0}` | `invalid`。キーワードの引数に誤りがある |
| `{"anyOf":[true,{"$ref":"#"}]}` | `unsupported`。結果を返す前に未対応の機能を報告する |
| 十進数のスケールが 100000 を超える | 値の変換を中断する。スキーマ側では `resource` |

未知のキーワードも `unsupported` にする。これは対応範囲を利用者に知らせる Weblib 側の判断。[Core §4.3](https://json-schema.org/draft/2020-12/json-schema-core#section-4.3) には未知の語を注釈として扱う規則があり、未対応の文書が規格違反とは限らない。メタスキーマによる文書全体の妥当性検査も未実装。

## 信頼の前提と検査

`validate_iff` の出発点は Lean の `Schema` と `Value`。原文の解釈、`Lean.Json.parse` による読み取りと重複キーの扱い、`Value.ofJson` と `Draft202012.compile` の変換の正しさ、ネイティブ実行はこの定理に含まれない。

```sh
lake build validate
python3 tests/jsonschema/suite.py
```

[公式テスト集の固定版](https://github.com/json-schema-org/JSON-Schema-Test-Suite/tree/b529d5fbf5e200f4723c3a7f895ca1e8aeb07572/validation)から、2020-12 に該当する直下の事例と一部の数値事例を選ぶ。タグは無指定と `format-annotation` が対象。[検査コード](../../tests/jsonschema/suite.py)は十進数の精度を保ってネイティブ実行に渡し、期待値と比較する。選んだ 1,392 件のうち 52 ファイルの 920 件で一致し、472 件は未対応として区別した。初回の取得時に [SHA-256](../../tests/jsonschema/upstream.json) を検査する。オフラインでは同じアーカイブのパスを `WEBLIB_SCHEMA_SUITE` に指定できる。

## 次の研究課題

[MCP の基本仕様](https://modelcontextprotocol.io/specification/2026-07-28/basic) は 2020-12 を既定とし、[ツール](https://modelcontextprotocol.io/specification/2026-07-28/server/tools)の `inputSchema` と `outputSchema` に応用できる。現在はこの要件の一部を試せる段階。

1. `$defs` とローカル `$ref` では、参照先を決める規則と評価が停止する根拠を分けたい。まず文書内だけで完結する非循環の参照から始める。現在、検証中のネットワーク取得は一切行わない。
2. [Core §11](https://json-schema.org/draft/2020-12/json-schema-core#section-11) の `unevaluatedProperties` と `unevaluatedItems` には、成功した枝がどの位置を評価したかという情報も要る。既存の合否の定理を保ったまま、結果をどう豊かにできるか。
3. `pattern` と `patternProperties` には正規表現の意味と実行資源の検討が要る。将来の外部入力では、深さや計算量にも上限を設け、制限による中断と不適合を区別したい。
