# 最初の例　2月29日を判定する

[ドキュメント](../README.ja.md) · [English](date.md) · [Lean の定義](../../Spec/FullDate.lean)

API の入力欄に生年月日が届いたとする。ハイフンの位置と桁数を確認しても、`2025-02-29` は通ってしまう。ここで必要な二つの条件を分けてみよう。

| 入力 | 書式に合う | 暦にその日がある |
| --- | --- | --- |
| `2024-02-29` | はい | はい |
| `2025-02-29` | はい | いいえ |
| `2024-2-29` | いいえ | この書式では読めない |

[RFC 3339 §5.6](https://www.rfc-editor.org/rfc/rfc3339.html#section-5.6) の `full-date` は年4桁、月2桁、日2桁をハイフンでつなぐ。[§5.7](https://www.rfc-editor.org/rfc/rfc3339.html#section-5.7) には、月とうるう年によって変わる日の上限が書かれている。

## 手元で試す

[導入手順](../../README.ja.md)を済ませたプロジェクトか、Weblib のリポジトリで次のコードを `DateExample.lean` に保存し、`lake lean DateExample.lean` を実行する。

```lean
import FullDate
open FullDate

#eval isValid "2024-02-29"  -- true
#eval isValid "2025-02-29"  -- false
#eval isValid "2024-2-29"   -- false

example (s : String) (h : Valid s) : Shape s := h.shape
```

`#eval` は一つの入力を計算する。最後の `example` はすべての文字列についての主張で、Lean が証明を検査する。成功すると最後の行には何も表示されない。

| コード | 読み方 |
| --- | --- |
| `(s : String)` | 任意の文字列を一つ選び、`s` と呼ぶ |
| `(h : Valid s)` | その文字列が日付を表すという証拠を `h` と呼ぶ |
| `: Shape s` | 書式に合うことを示したい |
| `:= h.shape` | 証拠 `h` に定理 [`Valid.shape`](../../Spec/FullDate.lean) を適用する |

逆向きは成り立たない。表の2行目をそのまま Lean で確かめられる。

```lean
import FullDate
open FullDate

example : Shape "2025-02-29" ∧ ¬Valid "2025-02-29" := by
  rw [← parse_iff, ← isValid_iff]
  decide +kernel
```

`∧` は「かつ」、`¬` は否定。ここでは書式の条件と暦の条件を、それぞれ対応する判定器で計算できる形に書き換えている。

## 証明が届くところ

[`isValid_iff`](../../Spec/FullDate.lean) は、どの文字列についても判定が成功することと、その文字列が表す日があることが同値だと示す。`unique` はその日が一つに決まることを示す。

暦には Lean 標準ライブラリの `Std.Time.PlainDate` を採用している。その暦と RFC の全規則の一致は別途確認が必要。時刻、時差、うるう秒もこの定義の範囲外だ。

JSON Schema では、標準の設定で `format: "date"` を指定しても不正な日付が自動で拒否されるわけではない。ここで試したのは[日付の判定器そのもの](../../Spec/JsonSchema/Formats.lean)だ。[文書を検査する設定](../jsonschema/document.ja.md)とは区別する。

次に、[文法から型を導く手順](abnf.ja.md)で日付の各桁がどう表現されるかを読むか、[JSON Schema の章](../jsonschema/README.ja.md)で値に条件を付ける方法を試せる。
