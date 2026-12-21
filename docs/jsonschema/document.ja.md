# 二つの JSON テキストから合否を導く

[ドキュメント](../README.ja.md) · [JSON Schema](README.ja.md) · [English](document.md) · [定義と定理](../../Spec/JsonSchema/Document.lean) · [実例](../../examples/JsonSchema/References.lean)

JSON Schema では、共通のルールに名前を付け、ほかの場所から `$ref` で参照できる。次の例では `named` に名前の検査を任せ、余ったフィールドを呼び出し側で拒否する。

```json
{
  "$defs": {
    "named": {
      "type": "object",
      "properties": {"name": {"type": "string"}},
      "required": ["name"]
    }
  },
  "$ref": "#/$defs/named",
  "unevaluatedProperties": false
}
```

`{"name":"Ada"}` は通る。`$ref` の先の `properties` が `name` を検査し、成功すると、その位置が呼び出し元にも伝わる。`{"name":"Ada","age":36}` では `age` が残り、`unevaluatedProperties` の `false` が拒否する。

ここで `unevaluatedProperties` を `additionalProperties` に替えると、最初の入力も通らなくなる。後者が見るのは同じスキーマオブジェクトにある `properties` と `patternProperties` だ。参照先の宣言はそこに含まれない。この違いが、合否に加えて**検査した位置**を記録する理由だ。[Core §10.3.2](https://json-schema.org/draft/2020-12/json-schema-core#section-10.3.2) と [§11](https://json-schema.org/draft/2020-12/json-schema-core#section-11) を参照。

## 判定は一つに決まるか

[`Judgment rules env uri schema input r`](../../Spec/JsonSchema/Document.lean) は三つの事実を組み合わせる。

1. `Describes` がスキーマのテキスト `schema` を読み、キーワードの値と子スキーマの位置を確かめる。
2. `InstanceOf` が入力テキスト `input` から値を得る。両方に [JSON の同じ受信方針](../json/README.ja.md)を使う。
3. `Evaluates` が文書の取得 URI を起点に参照先を索引に登録し、結果 `r` までの有限の導出を要求する。

結果は `.valid covered` か `.invalid`。導出が存在するならその結果は一意だ。さらに正確なパーサーなら、導出の存在と、ある深さで実際にその結果を得られることが同値になる。

```lean
import JsonSchema
open JsonSchema.Draft202012

example (a : Judgment rules env uri schema input r)
    (b : Judgment rules env uri schema input t) : r = t :=
  a.unique b

example {parse} (p : JsonText.ExactParser parse) :
    Judgment rules env uri schema input r ↔
      ∃ n, checkText parse rules env uri schema input n = some r :=
  judgment_iff p
```

[`Derives`](../../Spec/JsonSchema/Document/Evaluation.lean) の規則は二つ。結果が確定したら終わる。子に問い合わせるときは、子の答えの導出と、その答えを使って続きの判定を導く証明が要る。規則に深さの上限は出てこない。`run_stable` により、いったん得た結果は深さの上限を増やしても変わらない。

**判定がない場合もある。** 未解決の参照やアドレスの衝突は入力の不適合を意味しない。`checkText` の `none` には深さ不足も含まれる。原因を調べるには `read` と `run` を分ける。[`no_verdict`](../../examples/JsonSchema/References.lean) は、例のローカルな環境で `{"$ref":"#"}` に対応する文書には、どの入力についても有限の判定が存在しないことを示す。

```sh
lake build JsonTextLean JsonSchemaLean
lake env lean examples/JsonSchema/References.lean
```

## 原典と定義を照らし合わせる

| 原典 | Lean で決めていること |
| --- | --- |
| [Core §§7–8](https://json-schema.org/draft/2020-12/json-schema-core#section-7) | [語彙](../../Spec/JsonSchema/Document/Vocabulary.lean)と[文書の構造](../../Spec/JsonSchema/Document/Syntax.lean)。`$schema` で方言を選び、登録したメタスキーマの `$vocabulary` を参照する。未知の必須語彙では処理を中断する。未知のキーワードの中には降りない |
| [Core §8.2](https://json-schema.org/draft/2020-12/json-schema-core#section-8.2) | [索引と参照](../../Spec/JsonSchema/Document/References.lean)。`$id`、[JSON Pointer](https://www.rfc-editor.org/rfc/rfc6901.html)、アンカーを扱う。`$dynamicRef` は静的な参照先が動的アンカーのときに限り、動的スコープを外側から探す |
| [Validation §6](https://json-schema.org/draft/2020-12/json-schema-validation#section-6) | [個々の制約](../../Spec/JsonSchema/Document/Keywords.lean)は正規化済みの述語を再利用する。`Environment.correct` は、その判定器が [`Conforms`](../../Spec/JsonSchema/Conformance.lean) を満たす証明を要求する |
| [Core §§10–11](https://json-schema.org/draft/2020-12/json-schema-core#section-10) | [各キーワードの適用](../../Spec/JsonSchema/Document/Evaluation.lean)と[結果の合成](../../Spec/JsonSchema/Document/Outcome.lean)。`anyOf` の成功した枝すべてと `contains` に合うすべての位置を考慮し、失敗した枝の位置は捨てる。子の内部の位置と親から見た位置を分ける |

## 何を出力してよいか

[`Flag`](../../Spec/JsonSchema/Output.lean) は、スキーマ、入力、出力という三つの JSON テキストの関係を定める。[Core §12.4.1](https://json-schema.org/draft/2020-12/json-schema-core#section-12.4.1) の最小の出力を選んだ。

| 出力例 | その内容のテキストを返せる必要十分条件 |
| --- | --- |
| `{"valid":true}` | `Validates` が成り立つ（`Flag.positive`） |
| `{"valid":false}` | `.invalid` の導出がある（`Flag.negative`） |

したがって未解決の参照を `false` で報告することはできない。空白やエスケープの方法は固定しない。

## どこまでを仮定しているか

- `Syntax` と `Environment` の既定値は [URI の文法と参照解決](../standards/addresses.ja.md)を使う。正規表現の字句検査・検索と外部リソースは呼び出し側から渡す。URI の規則を差し替える場合はその対応も別途確かめる。評価中のネットワーク取得はない。
- [Validation §§7–9](https://json-schema.org/draft/2020-12/json-schema-validation#section-7) の `format` は標準方言で注釈として扱う。検査を必須とする方言では [`Formats`](../../Spec/JsonSchema/Document/Vocabulary.lean) を要求する。全標準形式を扱い、認識する各形式について少なくとも一つ拒否する文字列があることを型で求める。個々の形式の意味との一致は `Formats.Implements` に分けた。[`provedFormats`](../../Spec/JsonSchema/Formats.lean) にある六つの形式 は指定の判定器を使う場合にこの条件を満たす。[ほかの形式](../standards/README.ja.md)には外部の前提が残る。未知の形式は読み取り時に処理を中断する。
- 埋め込みコンテンツの復号、全注釈の収集、Basic・Detailed・Verbose の出力、任意のメタスキーマによる文書全体の検査は対象外。
- [外部照合](../../Interop/JsonSchema/suite.mjs)では既知のスキーマに対して URI の検査・参照解決を Lean で行い、1,392 件の合否が一致した。正規表現の字句検査は省き、検索に [Node.js の RegExp](../../Interop/JsonSchema/regex.mjs) を使う。別に[六形式の検査](../../Interop/JsonSchema/suite.mjs)で234件が一致した。
- [正規化する CLI](implementation.ja.md) については `Normalizes.correct` の前提を別途証明する必要がある。

形式の検査機能を提供しない場合、語彙の宣言が必須か任意かで結果が変わる。他に語彙を指定しなければ Core が残る。

```lean
import JsonSchema
open JsonSchema.Draft202012

example : Vocabulary.select none [(Vocabulary.uri .formatAssertion, .boolean true)] =
    .error (.unsupported (Vocabulary.uri .formatAssertion)) := by rfl

example : Vocabulary.select none [(Vocabulary.uri .formatAssertion, .boolean false)] =
    .ok [.core] := by rfl
```
