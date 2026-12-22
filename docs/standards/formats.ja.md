# JSON Schema の 19 形式

[規格の依存関係](README.ja.md) · [文書の評価](../jsonschema/document.ja.md) · [English](formats.md)

`{"type":"string","format":"date"}` に `"2025-02-29"` を渡す。標準方言では文字列なので通る。`format` を検査する方言で Weblib の [`date` の定義](date.ja.md)を使うと、暦にその日がないため不適合になる。

## 形式を提供することと判定の正しさ

[Validation §§7.2–7.3](https://json-schema.org/draft/2020-12/json-schema-validation#section-7.2) の要件を次のように分けた。

- [`Formats`](../../Spec/JsonSchema/Document/Vocabulary.lean) — 19 形式すべてに判定器があり、対応する各形式で少なくとも一つの文字列を拒否する
- [`Formats.Implements`](../../Spec/JsonSchema/Document/Vocabulary.lean) — 指定した形式の判定器がすべての文字列についてその形式の定義と一致する

たとえば全入力を拒否する関数を全形式に登録しても前者の条件は満たせる。後者を示すには各形式の意味が要る。

## 定義と判定器の一致を証明した 6 形式

[`provedFormats`](../../Spec/JsonSchema/Formats.lean) は形式名、意味、判定器、同値の証明をまとめたリストだ。`StringFormat.implements` は、登録された関数がこの判定器と一致するときに `Formats.Implements` を導く。

| 形式 | 読む箇所 | 必要な数学と境界 |
| --- | --- | --- |
| `json-pointer` | [6901 §§3–5](https://www.rfc-editor.org/rfc/rfc6901.html#section-3) | 復号済み文字列で[判定器との同値](../../Spec/JsonPointer/Grammar.lean)を証明済み。対象の存在は別の関係 |
| `relative-json-pointer` | [draft -01](https://datatracker.ietf.org/doc/html/draft-handrews-relative-json-pointer-01#section-3) → [6901](https://www.rfc-editor.org/rfc/rfc6901.html) | [構文](../../Spec/JsonPointer/Relative.lean)は RFC 6901 の配列添字と同じ書式で階層数を書き、ポインターか `#` を続ける。祖先をたどる評価は対象外 |
| `uri`, `uri-reference` | [3986 §§2–5](https://www.rfc-editor.org/rfc/rfc3986.html#section-2) | [判定器の同値](../../Spec/Uri/Grammar.lean)と[相対解決の条件](../../Spec/Uri/Resolution.lean)を証明済み。[比較と正規化](../../Spec/Uri/Comparison.lean)は形式の検査とは別に扱う |
| `uuid` | [4122 §3](https://www.rfc-editor.org/rfc/rfc4122.html#section-3) | [文字列表現](../../Spec/Uuid.lean)の十六進数の桁数と区切りを扱う。[9562 §4](https://www.rfc-editor.org/rfc/rfc9562.html#section-4) と同じ表記。URN、バージョンの意味、生成方法は対象外 |
| `date` | [3339 §§5.6–5.7](https://www.rfc-editor.org/rfc/rfc3339.html#section-5.6), [App. C](https://www.rfc-editor.org/rfc/rfc3339.html#appendix-C) | [`date`](../../Spec/FullDate.lean) は年・月・日の書式と Std の暦を組み合わせる。[うるう日の例](../../examples/Porting/Date.lean)。時刻、時差、うるう秒は未対応 |

公開テスト集では [234 件](../../Interop/README.ja.md)をこの 6 形式の判定器に直接渡して照合した。全 19 形式を提供する `Formats` はまだ用意していない。

## 残る 13 形式と参照先

| 形式 | 読む箇所 | 必要な数学と境界 |
| --- | --- | --- |
| `iri`, `iri-reference` | [3987 §§2–3](https://www.rfc-editor.org/rfc/rfc3987.html#section-2) → [3986](https://www.rfc-editor.org/rfc/rfc3986.html), [3629](https://www.rfc-editor.org/rfc/rfc3629.html) | Unicode の許容範囲と URI への写像。正規化をどの入力に施すか明示 |
| `uri-template` | [6570 §2](https://www.rfc-editor.org/rfc/rfc6570.html#section-2) | 全レベルのテンプレートの構文。変数環境から URI への展開は次の問題 |
| `date-time`, `time` | [3339 §§5.6–5.7](https://www.rfc-editor.org/rfc/rfc3339.html#section-5.6), [App. C](https://www.rfc-editor.org/rfc/rfc3339.html#appendix-C) | 時刻、時差、うるう秒の扱い。`date-time` では日付との組み合わせも必要 |
| `duration` | [3339 App. A](https://www.rfc-editor.org/rfc/rfc3339.html#appendix-A) | Validation が指定する ISO 8601 の生成規則。月を固定秒数に変換する必要はない |
| `ipv4`, `ipv6` | [2673 §3.2](https://www.rfc-editor.org/rfc/rfc2673.html#section-3.2), [4291 §2.2](https://www.rfc-editor.org/rfc/rfc4291.html#section-2.2) | 十進 4 成分の範囲、ゼロ圧縮の展開、IPv4 混在形。引用先の 2673 は [6891](https://www.rfc-editor.org/rfc/rfc6891.html) で廃止。3986 の文法との一致は要検討 |
| `hostname`, `idn-hostname` | [1123 §2.1](https://www.rfc-editor.org/rfc/rfc1123.html#page-13), [5890 §2.3.2.3](https://www.rfc-editor.org/rfc/rfc5890.html#section-2.3.2.3), [5891 §4.4](https://www.rfc-editor.org/rfc/rfc5891.html#section-4.4) | 分割と長さ、ASCII・国際化ラベルの関係。DNS 検索は不要 |
| `email`, `idn-email` | [5321 §4.1.2](https://www.rfc-editor.org/rfc/rfc5321.html#section-4.1.2), [6531 §3.3](https://www.rfc-editor.org/rfc/rfc6531.html#section-3.3) | SMTP の `Mailbox` と拡張規則。引用符、ドメイン、アドレスリテラルを含む。配達可能性は問わない |
| `regex` | [Validation §§4.3, 7.3.8](https://json-schema.org/draft/2020-12/json-schema-validation#section-7.3.8), [ECMA-262 §21.2](https://262.ecma-international.org/11.0/#sec-patterns) | パターンの構文と `pattern` の部分一致検索を分ける。後方参照は一般の正規言語を超える |

### 国際化されたメールアドレスと正規表現の版

1. `idn-email` は [6531 §3.3](https://www.rfc-editor.org/rfc/rfc6531.html#section-3.3) の `=/` で元の規則を拡張する。局所部は [5322 §3.2.3](https://www.rfc-editor.org/rfc/rfc5322.html#section-3.2.3) の `atext` と [6532 §3.1](https://www.rfc-editor.org/rfc/rfc6532.html#section-3.1) の `UTF8-non-ascii` を経て 3629 に戻る。ここではオクテット単位の規則を Unicode 文字に直接適用できない。
2. ドメイン側には [U-label](https://www.rfc-editor.org/rfc/rfc5890.html#section-2.3.2.1)、[NFC](https://www.unicode.org/reports/tr15/)、[Punycode](https://www.rfc-editor.org/rfc/rfc3492.html)、[コードポイントの分類と文脈](https://www.rfc-editor.org/rfc/rfc5892.html)、[双方向文字の条件](https://www.rfc-editor.org/rfc/rfc5893.html) がある。Unicode データの版と、どの条件をラベルに課すかを先に決める。これらは `idn-hostname` と共有できる。
3. 正規表現は [Core §15.1](https://json-schema.org/draft/2020-12/json-schema-core#section-15.1) と [Validation §11.1](https://json-schema.org/draft/2020-12/json-schema-validation#section-11.1) がともに第11版を挙げるが、後者のリンク先は第5.1版。調査では書誌の版を選んだ。こうした選択は自動更新しない。
