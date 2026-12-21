# 条文を Lean に移す

[ドキュメント](../README.ja.md) · [地図](README.ja.md) · [English](porting.md) · [レビューの観点](../principles.ja.md)

このガイドでは JSON Pointer の `/01` を例に、規格の一節から Lean の定義と証明を作る。最初に、同じ入力を三つの場面に置いてみる。

| 場面 | 結果 | 根拠 |
| --- | --- | --- |
| `/01` をポインターとして読む | 正しい。キーは `01` | [§3 の構文](../../Spec/JsonPointer/Grammar.lean) |
| `{"01":"A"}` に適用する | `"A"` を指す | [§4 のオブジェクトの規則](../../Spec/JsonPointer.lean) |
| `["A","B"]` に適用する | 指す要素がない。添字に余分な先頭ゼロは使えない | [§4 の配列の規則](../../Spec/JsonPointer.lean) |

こうして例を並べると、文字列の書き方を検査する段階で `01` を拒否すると、正しいオブジェクトのキーまで失うと分かる。そこで、ポインターの構文と値を選ぶ操作に別の定義を与える。

## 1　文法があるとき

[RFC 6901 §4](https://www.rfc-editor.org/rfc/rfc6901.html#section-4) は配列の添字を ABNF という記法で指定している。規則は「単独の `0`、またはゼロ以外の数字に0個以上の数字が続く」。転記した定義を使って、先ほどの区別を証明できる。

```lean
import JsonPointer
open JsonPointer

example : Syntax "/01" := by
  rw [← isPointer_iff]
  decide +kernel

example : ¬ArrayIndex "01" := by
  rw [arrayIndex_iff]
  simp
```

この例を `PointerExample.lean` に保存し、`lake lean PointerExample.lean` で検査できる。自分で条文を転記するときは [ABNF の詳しい手順](abnf.ja.md)へ。

## 2　文章だけのとき

[JSON-RPC §4.1](https://www.jsonrpc.org/specification#notification) では、通知かどうかの条件と、サーバーに課す義務を分ける。入力の `none` はフィールドの省略。出力の `none` は無応答。`some .null` は値がある。

```lean
import JsonRpc
open JsonRpc

example (input : Spec.request j (.notification c)) :
    member? j "id" = none := input.2

example (serverOk : Compliant api server)
    (input : Spec.request j (.notification c)) :
    server (some j) = none :=
  serverOk.notification_silent input
```

[§6](https://www.jsonrpc.org/specification#batch) で応答の順序が自由なら、比較は [`List.Perm`](../../Spec/JsonRpc/Batch/Permutation.lean) で行う。集合にすると、同じ ID の二つの応答を一つ消す誤りを見落とす。こうして**最初の反例から定義を選ぶ**。

規範語は対象の版の解釈に従う。[RFC 2119](https://www.rfc-editor.org/rfc/rfc2119.html) と [RFC 8174](https://www.rfc-editor.org/rfc/rfc8174.html) を参照。MUST には義務を負う主体と適用条件を書く。MUST NOT には禁止される観測を書く。SHOULD は推奨条件と例外の扱いを分け、MAY は許された選択を残す。JSON の名前の一意性や RPC の数値 ID の推奨を文法に埋め込まない。

## 3　文法と文章をつなぐ

[JSON Pointer](../../Spec/JsonPointer.lean) は一つの規格で両方を試した例。

| 条文 | 定義と証明 | 決めた境界 |
| --- | --- | --- |
| [§3](https://www.rfc-editor.org/rfc/rfc6901.html#section-3) | [`Syntax` と `syntax_iff`](../../Spec/JsonPointer/Grammar.lean) | Unicode スカラー文字列において、文法に合うこととキー列の表記であることが同値 |
| [§4](https://www.rfc-editor.org/rfc/rfc6901.html#section-4) | [`decode_iff`](../../Spec/JsonPointer/Token.lean) | `/` で分割してからエスケープを一回だけ戻す。`~01` は `~1` になる |
| §4 と [§7](https://www.rfc-editor.org/rfc/rfc6901.html#section-7) | `Step`、`Follows`、`Selects.unique`、`selects_append_iff` | オブジェクトでは該当名が一つだけ、配列では正規の十進添字かつ範囲内。`-` は配列の実在要素を選ばない。エラーの通知方法は利用側に残す |
| [§5](https://www.rfc-editor.org/rfc/rfc6901.html#section-5) と [Validation §7.3.7](https://json-schema.org/draft/2020-12/json-schema-validation#section-7.3.7) | `isPointer_iff` | JSON 文字列を復号した後の形式を判定する。参照先の存在は要求しない。[§6 の URI フラグメント](../../Spec/JsonPointer/Fragment.lean)は別の定義 |

```lean
import JsonPointer
import JsonSchema.Document.Vocabulary

example (provider : JsonSchema.Draft202012.Formats)
    (h : provider.lookup "json-pointer" = some JsonPointer.isPointer) :
    provider.Implements "json-pointer" JsonPointer.Syntax :=
  ⟨_, h, fun _ => JsonPointer.isPointer_iff⟩
```

この証明は一つの形式を扱う。同じ構造を[六形式](../../Spec/JsonSchema/Formats.lean)で共有できる。19 形式すべてを扱うプロバイダーの存在はまだ示していない。[日付](../../examples/Porting/Date.lean)では同じ文法に合う二つの文字列が、暦の規則で初めて分かれる。

## 4　ほかの条文に使う型を選ぶ

| 原文が決めていること | 最初に書く Lean の型 | 最初に確かめる性質 |
| --- | --- | --- |
| 語の並び。ABNF がある | `Abnf.Accepts g rule word` | 短い導出と、似た不正な語の排除 |
| 値の形。常に共存するフィールド | `structure` | 構成可能性、射影 |
| どれか一つの形。要求と通知など | `inductive` | 場合の網羅性、排他性 |
| 値の制約。日付や添字など | `Valid : α → Prop`。証拠を持ち運ぶなら `{x // Valid x}` | 境界での成立・不成立 |
| 表記と意味の対応 | `Denotes : Text → α → Prop` | 値の一意性、表現できる範囲 |
| 文脈によって変わる一手 | `Step : State → Input → State → Prop` | 一手の前提、失敗時の扱い |
| その繰り返しや再帰参照 | 有限の導出を表す `inductive … : … → Prop` | 合成、停止の前提、導出のない場合 |
| 許される複数の応答 | `Permitted : Request → Reply → Prop` | 規格が許す変更に対する不変性 |
| 他規格に委ねた判定 | 独立した `Meaning : α → Prop` と `∀ a, test a = true ↔ Meaning a` | 関数を交換しても結果が同じか |

この表の各行がファイルになるわけではない。単独で述べられる命題は定義のすぐそばに置く。別の章からも使う規則が見つかったら、依存先を小さく切り出す。たとえば [Schema の索引](../../Spec/JsonSchema/Document/References.lean)が必要とするのは [一つのキーのエスケープ](../../Spec/JsonPointer/Token.lean)だけだ。

## 5　レビュー用に残すもの

1. 原典の版と節、主体、入力単位、観測可能な結果を定義の直前に書く。
2. 区別すべき二例を並べる。例を関数の実行で確認したのか、命題として証明したのかも残す。
3. 必要な定義と定理だけを上位に公開する。実装があるなら、成功と失敗の両方向が仕様に合うか確かめる。
4. 未解決の参照、外部の規則、資源制限による中断を不適合と混ぜない。原文との対応を人が点検する箇所を明記する。
