# Lean 入門　2 月 29 日を例に証明を読む

[ドキュメント](../README.ja.md) · [English](date.md) · [Lean の定義](../../Spec/FullDate.lean)

`2025-02-29` は日付の書式に合います。ところが 2025 年の 2 月は 28 日までです。Weblib はこの二つの判断にそれぞれ名前を付けています。

- `Shape s` — 文字列 `s` が `YYYY-MM-DD` の書式に合う
- `Valid s` — その書式で `s` が暦のある日を表す

| 入力 | `Shape` | `Valid` |
| --- | --- | --- |
| `2024-02-29` | はい | はい |
| `2025-02-29` | はい | いいえ |
| `2024-2-29` | いいえ | いいえ |

[RFC 3339 §5.6](https://www.rfc-editor.org/rfc/rfc3339.html#section-5.6) の `full-date` は年 4 桁、月 2 桁、日 2 桁をハイフンでつなぎます。[§5.7](https://www.rfc-editor.org/rfc/rfc3339.html#section-5.7) には、月とうるう年によって変わる日の上限が書かれています。

## 個々の入力を試してから一般の定理を読む

[導入手順](../../README.ja.md)を済ませたプロジェクトか、Weblib のリポジトリで次のコードを `DateExample.lean` に保存し、`lake lean DateExample.lean` を実行します。

```lean
import FullDate
open FullDate

#eval isValid "2024-02-29"  -- true
#eval isValid "2025-02-29"  -- false
#eval isValid "2024-2-29"   -- false

example (s : String) (h : Valid s) : Shape s := h.shape
```

`#eval` はそれぞれの入力について `true` か `false` を表示します。最後の `example` では「日付を表すすべての文字列は書式に合う」と主張し、その証明を与えています。Lean が証明を受け入れるとこの行には何も表示されません。

| コード | 読み方 |
| --- | --- |
| `(s : String)` | 任意の文字列を一つ選び、`s` と呼ぶ |
| `(h : Valid s)` | その文字列が日付を表すという証拠を `h` と呼ぶ |
| `: Shape s` | 書式に合うことを示したい |
| `:= h.shape` | 証拠 `h` に定理 [`Valid.shape`](../../Spec/FullDate.lean) を適用する |

## 逆が成り立たないことを証明する

書式に合っても暦に該当する日がない例を一つ示せば十分です。次のコードは単独で実行できます。

```lean
import FullDate
open FullDate

example : Shape "2025-02-29" ∧ ¬Valid "2025-02-29" := by
  rw [← parse_iff, ← isValid_iff]
  decide +kernel
```

`∧` は「かつ」、`¬` は否定です。`by` の後の 2 行が証明です。

1. `rw` で `Shape` と `Valid` をそれぞれ計算できる条件に書き換えます。`←` は同値の定理を右から左に使う指定です。
2. `decide +kernel` で書き換えた命題を Lean カーネルに計算させます。

## ここで使った暦

Weblib は日付が表す日を [`Represents`](../../Spec/FullDate.lean) で定めます。暦には Lean 標準ライブラリの `Std.Time.PlainDate` を使います。`isValid_iff` は判定の成功とそのような日の存在が同値であることを、`unique` は日が一つに決まることを示します。

この暦と RFC の暦の規則がすべて一致するかは別途確認が必要です。ここで扱ったのは `full-date` だけです。時刻や時差、うるう秒は含みません。

次は[文法から日付の型を作る仕組み](abnf.ja.md)や、[JSON Schema が日付を検査する条件](formats.ja.md)を読めます。
