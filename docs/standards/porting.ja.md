# 規格の一節から Lean の定義と証明を作る

[ドキュメント](../README.ja.md) · [地図](README.ja.md) · [English](porting.md) · [レビューの観点](../principles.ja.md)

JSON Pointer は JSON の中の値を指定する文字列だ。たとえば `/city` はオブジェクトの `city` を指す。次の `/01` は読む対象によって意味が変わる。

| 場面 | 結果 | 根拠 |
| --- | --- | --- |
| `/01` をポインターとして読む | 正しい。キーは `01` | [§3 の構文](../../Spec/JsonPointer/Grammar.lean) |
| `{"01":"A"}` に適用する | `"A"` を指す | [§4 のオブジェクトの規則](../../Spec/JsonPointer.lean) |
| `["A","B"]` に適用する | 指す要素がない。添字に余分な先頭ゼロは使えない | [§4 の配列の規則](../../Spec/JsonPointer.lean) |

ポインターを読む段階で `01` を拒否すると、正しいオブジェクトのキーまで失う。そこで構文と値を選ぶ操作に別の定義を与える。

## 1　文法があるとき

[RFC 6901 §4](https://www.rfc-editor.org/rfc/rfc6901.html#section-4) は配列の添字を ABNF という記法で指定している。規則は「単独の `0`、またはゼロ以外の数字に 0 個以上の数字が続く」。この規則を使って先ほどの区別を証明する。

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

原文の受理を主張するときは、版を選んで `Abnf.Source.read` に元の改行のまま渡す。`abnf%` は字下げと改行を補正する。たとえば行末に CRLF がない抜粋も展開できる。[両版を区別する例](../../examples/Abnf.lean)も参照。

## 2　構文から値の選択へ進む

ここまでの議論に JSON の文書は必要なかった。配列から要素を選べないことは [`Step`](../../Spec/JsonPointer.lean) を使って別に示す。

```lean
import JsonPointer
open JsonPointer

example (xs : List JsonText.Value) (child : JsonText.Value) :
    ¬Step (.arr xs) "01" child := by
  intro h
  have bad : ¬ArrayIndex "01" := by
    rw [arrayIndex_iff]
    simp
  exact bad h.1
```

`h` があれば `h.1` は `01` が配列の添字として正しいという証拠になる。上の `bad` と矛盾するため、配列の内容や長さによらずこの一歩は存在しない。

| 条文 | 定義と証明 | 決めた境界 |
| --- | --- | --- |
| [§3](https://www.rfc-editor.org/rfc/rfc6901.html#section-3) | [`Syntax` と `syntax_iff`](../../Spec/JsonPointer/Grammar.lean) | Unicode スカラー文字列において、文法に合うこととキー列の表記であることが同値 |
| [§4](https://www.rfc-editor.org/rfc/rfc6901.html#section-4) | [`decode_iff`](../../Spec/JsonPointer/Token.lean) | `/` で分割してからエスケープを一回だけ戻す。`~01` は `~1` になる |
| §4 と [§7](https://www.rfc-editor.org/rfc/rfc6901.html#section-7) | `Step`、`Follows`、`Selects.unique`、`selects_append_iff` | オブジェクトでは該当名が一つだけ、配列では正規の十進添字かつ範囲内。`-` は配列の実在要素を選ばない。エラーの通知方法は利用側に残す |
| [§5](https://www.rfc-editor.org/rfc/rfc6901.html#section-5) と [Validation §7.3.7](https://json-schema.org/draft/2020-12/json-schema-validation#section-7.3.7) | `isPointer_iff` | JSON 文字列を復号した後の形式を判定する。参照先の存在は要求しない。[§6 の URI フラグメント](../../Spec/JsonPointer/Fragment.lean)は別の定義 |

### JSON Schema から構文だけを再利用する

```lean
import JsonPointer
import JsonSchema.Document.Vocabulary

example (provider : JsonSchema.Draft202012.Formats)
    (h : provider.lookup "json-pointer" = some JsonPointer.isPointer) :
    provider.Implements "json-pointer" JsonPointer.Syntax :=
  ⟨_, h, fun _ => JsonPointer.isPointer_iff⟩
```

`provider` がこの判定器を返すという仮定の下で、`json-pointer` の形式検査が `Syntax` と一致することを示した。他の形式に関する証明は [19 形式の一覧](formats.ja.md)で確認できる。

## 3　文章で書かれた義務を表す

[JSON-RPC §4.1](https://www.jsonrpc.org/specification#notification) では、通知かどうかの条件と、サーバーに課す義務を分ける。`member?` の `none` はフィールドの省略。出力の `none` は無応答。`some .null` は値がある。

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

[§6](https://www.jsonrpc.org/specification#batch) で応答の順序が自由なら、比較は [`List.Perm`](../../Spec/JsonRpc/Batch/Permutation.lean) で行う。集合にすると、同じ ID の二つの応答を一つ消す誤りを見落とす。

規範語は対象の版の解釈に従う。[RFC 2119](https://www.rfc-editor.org/rfc/rfc2119.html) と [RFC 8174](https://www.rfc-editor.org/rfc/rfc8174.html) を参照。MUST には義務を負う主体と適用条件を書く。MUST NOT には禁止される観測を書く。SHOULD は推奨条件と例外の扱いを分け、MAY は許された選択を残す。JSON の名前の一意性や RPC の数値 ID の推奨を文法に埋め込まない。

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

定理は対応する定義の近くに置く。別の規格でも必要になった規則は共有する。たとえば [Schema の索引](../../Spec/JsonSchema/Document/References.lean)はパスを一段延ばすときに [`JsonPointer.segment`](../../Spec/JsonPointer/Token.lean) を使う。

## 5　レビュー用に残すもの

1. 原典の版と節、主体、入力単位、観測可能な結果を定義の直前に書く。
2. 区別すべき二例を並べる。例を関数の実行で確認したのか、命題として証明したのかも残す。
3. 必要な定義と定理だけを上位に公開する。実装があるなら、成功と失敗の両方向が仕様に合うか確かめる。
4. 未解決の参照、外部の規則、資源制限による中断を不適合と混ぜない。原文との対応を人が点検する箇所を明記する。

### 新しいモジュールを公開する

独立した規格 `Foo` なら `Spec/Foo.lean` を入口にする。[`lakefile.toml`](../../lakefile.toml) に `srcDir = "Spec"` のライブラリを登録し、[`Weblib.lean`](../../Weblib.lean) に `import Foo` を加える。リポジトリのルートで `lake test -- spec` を実行する。参照実装も追加した場合は [`AuditAll.lean`](../../tools/AuditAll.lean) にその入口を加え、`lake test -- proofs` を実行する。
