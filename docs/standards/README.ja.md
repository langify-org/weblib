# Weblib が形式化するもの

[ドキュメント](../README.ja.md) · [English](README.md) · [条文を Lean に移す](porting.ja.md) · [バイト列から参照先まで](addresses.ja.md) · [Std と Mathlib](reuse.ja.md) · [引用をたどる](references.ja.md)

この章は、新しい規格を追加するときに既存の定義を探すための地図だ。目的が決まっていて、対応するファイルを開きたいときは[分野別の一覧](../README.ja.md)を使える。

**ある文字列が JSON Pointer かどうかを知るのに、JSON パーサーは要るだろうか。** `/a~1b` の形だけなら、文字列と文法があればよい。どこを指すかを問う段階で、初めて JSON の木が要る。JSON Schema が参照先を探すには、さらに基底 URI やリソースの索引が要る。

このように、上の問いが必要とする**最小の定義**を下へたどる。規格が何を引用したかは[別の地図](references.ja.md)にした。そこには RFC 185 件を含む 222 項目がある。取り込むべきパッケージ数ではない。

## 意味の地図

矢印の左に材料、右にそこから定めるものを書く。これは意味上の関係で、ファイルの import 一覧とは異なる。

```text
終端の列 ＋ 生成規則                → 語の集合
文字列 ＋ エスケープ                → キー列
バイト列 → 文字列 → トークン列      → JSON の木
JSON の木 ＋ キー列                 → 部分木の選択
JSON の木 ＋ 受信方針               → 値
  値 ＋ 述語                       → JSON Schema の制約
  制約 ＋ 位置 ＋ 参照環境           → 文書の合否と評価済みの位置
  値 ＋ メソッドの契約              → JSON-RPC の許される応答
```

| 問い | 使える定義と定理 | どこから先が別の仕事か |
| --- | --- | --- |
| 何が一つの語か | [`Abnf.Derives`](../../Spec/Abnf.lean) は有限導出。[`derives_iff`](../../Spec/Abnf/Witness.lean) は、有限導出と探索を結ぶ。展開可能なら [`check_iff`](../../Spec/Abnf/Decision.lean) で判定し、[`codec`](../../Spec/Abnf/Codec.lean) で型付きの構文も得られる | 原文と展開された規則の照合。指定した深さでの失敗から不適合は言えない |
| バイト列が何を表すか | [`Wire.valid`](../../Spec/JsonText/Wire.lean) と [`validate_iff`](../../Spec/Utf8.lean) が JSON、RFC 3629 の文法、Lean の判定を結ぶ。[`Text`](../../Spec/JsonText/Grammar.lean) は重複や単独サロゲートを残して木を定める | 既存の JSON 文法と RFC 8259 の ABNF を機械的に突き合わせる証明 |
| 同じ文字列で同じ場所を選ぶか | [`JsonPointer.Syntax`](../../Spec/JsonPointer/Grammar.lean)、[`Selects.unique` と `selects_append_iff`](../../Spec/JsonPointer.lean)。連結は選択の合成。[`static_pointer`](../../Spec/JsonSchema/Document/References.lean) は URI フラグメントの静的解決と直接の索引検索の一致 | 索引全体と木の走査が一致する定理はまだない |
| 値にすると何が消えるか | [`Model.same_domain`](../../Spec/JsonText/Model.lean) は Schema と RPC が値を得られる入力範囲の一致を導ける。[`equivalent_iff`](../../Spec/JsonSchema/Invariance.lean) は正規化済みスキーマで観測できる差を特徴付ける | 名前の重複を拒否するなど、[受信方針](../json/README.ja.md)は明示する |
| 文書が与える合否は一意か | [`Judgment.unique`](../../Spec/JsonSchema/Document.lean) と [`Flag`](../../Spec/JsonSchema/Output.lean)。参照に有限の判定がない場合もある | [文書の前提](../jsonschema/document.ja.md)に正規表現、残る形式、利用できるリソースがある |
| 応答をどこまで変えられるか | [JSON-RPC](../jsonrpc/README.ja.md) の `TextExchange`、通知の無応答、ID の相関、[順列](../../Spec/JsonRpc/Batch/Permutation.lean) | メソッド個別の意味、通信路やスケジューリング。Schema は [メソッドの一例](../../examples/Greeting.lean)で使う |

## 原典の版が効く場所

- **JSON**　[RFC 8259 §§2–8](https://www.rfc-editor.org/rfc/rfc8259.html#section-2) の ABNF は [5234](https://www.rfc-editor.org/rfc/rfc5234.html)、交換時の UTF-8 は [3629 §4](https://www.rfc-editor.org/rfc/rfc3629.html#section-4) にさかのぼる。[ECMA-404](https://ecma-international.org/publications-and-standards/standards/ecma-404/) との文法の整合、Unicode の範囲、IEEE 754 で相互運用しやすい数の範囲は別々の問い。§6 からすべての数を浮動小数点に丸める義務は出ない。
- **JSON-RPC 2.0**　[§§1–2](https://www.jsonrpc.org/specification) は [RFC 4627 §2](https://www.rfc-editor.org/rfc/rfc4627.html#section-2) と RFC 2119 を参照する。4627 の最上位はオブジェクトか配列。Weblib は JSON の入口に 8259 を選ぶ。たとえば `null` 単独は構文解析に成功し、要求の形が不正なので `-32600` になる。この選択を古い版から自動的に導くことはできない。
- **JSON Schema Draft 2020-12**　[Core §8.2](https://json-schema.org/draft/2020-12/json-schema-core#section-8.2) では `$ref` を基底 URI に対して解決し、リソースとフラグメントを得る。[RFC 3986 §5](https://www.rfc-editor.org/rfc/rfc3986.html#section-5) と [6901 §6](https://www.rfc-editor.org/rfc/rfc6901.html#section-6) の境界が重要。たとえば `#/a%7E1b` は復号後に `/a~1b`、さらに一つのキー `a/b` になる。名前付きアンカーは別に解決する。`format` を無効にしても参照解決は残る。

## 19 形式に必要な概念

[Validation §§7.2–7.3](https://json-schema.org/draft/2020-12/json-schema-validation#section-7.2) と [`standardFormats`](../../Spec/JsonSchema/Document/Vocabulary.lean) を対応づける。標準方言では `format` は注釈。検査を必須とする方言では、全形式の判定器を提供する条件と、各判定器が原典に合う条件を分けた。**[六形式の判定器](../../Spec/JsonSchema/Formats.lean)** について、全入力で対応する Lean の定義と一致することを証明した。

| 形式 | 読む箇所 | 必要な数学と境界 |
| --- | --- | --- |
| `json-pointer` | [6901 §§3–5](https://www.rfc-editor.org/rfc/rfc6901.html#section-3) | 語とキー列の全単射。復号済み文字列で[判定器との同値](../../Spec/JsonPointer/Grammar.lean)を証明済み。対象の存在は別の関係 |
| `relative-json-pointer` | [draft -01](https://datatracker.ietf.org/doc/html/draft-handrews-relative-json-pointer-01#section-3) → [6901](https://www.rfc-editor.org/rfc/rfc6901.html) | [構文](../../Spec/JsonPointer/Relative.lean)は RFC 6901 の配列添字と同じ書式で階層数を書き、ポインターか `#` を続ける。祖先をたどる評価は対象外。 |
| `uri`, `uri-reference` | [3986 §§2–5](https://www.rfc-editor.org/rfc/rfc3986.html#section-2) | [判定器の同値](../../Spec/Uri/Grammar.lean)と[相対解決の条件](../../Spec/Uri.lean)を証明済み。比較・正規化は別の問題 |
| `iri`, `iri-reference` | [3987 §§2–3](https://www.rfc-editor.org/rfc/rfc3987.html#section-2) → [3986](https://www.rfc-editor.org/rfc/rfc3986.html), [3629](https://www.rfc-editor.org/rfc/rfc3629.html) | Unicode の許容範囲と URI への写像。正規化をどの入力に施すか明示 |
| `uri-template` | [6570 §2](https://www.rfc-editor.org/rfc/rfc6570.html#section-2) | 全レベルのテンプレートの構文。変数環境から URI への展開は次の問題 |
| `uuid` | [4122 §3](https://www.rfc-editor.org/rfc/rfc4122.html#section-3) | [文字列表現](../../Spec/Uuid.lean)の十六進数の桁数と区切りを扱う。[9562 §4](https://www.rfc-editor.org/rfc/rfc9562.html#section-4) と同じ表記。URN、バージョンの意味、生成方法は対象外。 |
| `date-time`, `date`, `time` | [3339 §§5.6–5.7](https://www.rfc-editor.org/rfc/rfc3339.html#section-5.6), [App. C](https://www.rfc-editor.org/rfc/rfc3339.html#appendix-C) | [`date`](../../Spec/FullDate.lean) は年・月・日の書式と Std の暦を組み合わせる。[うるう日の例](../../examples/Porting/Date.lean)。時刻、時差、うるう秒は未対応。 |
| `duration` | [3339 App. A](https://www.rfc-editor.org/rfc/rfc3339.html#appendix-A) | Validation が指定する ISO 8601 の生成規則。月を固定秒数に変換する必要はない |
| `ipv4`, `ipv6` | [2673 §3.2](https://www.rfc-editor.org/rfc/rfc2673.html#section-3.2), [4291 §2.2](https://www.rfc-editor.org/rfc/rfc4291.html#section-2.2) | 十進 4 成分の範囲、ゼロ圧縮の展開、IPv4 混在形。引用先の 2673 は [6891](https://www.rfc-editor.org/rfc/rfc6891.html) で廃止。3986 の文法との一致は要検討 |
| `hostname`, `idn-hostname` | [1123 §2.1](https://www.rfc-editor.org/rfc/rfc1123.html#section-2.1), [5890 §2.3.2.3](https://www.rfc-editor.org/rfc/rfc5890.html#section-2.3.2.3), [5891 §4.4](https://www.rfc-editor.org/rfc/rfc5891.html#section-4.4) | 分割と長さ、ASCII・国際化ラベルの関係。DNS 検索は不要 |
| `email`, `idn-email` | [5321 §4.1.2](https://www.rfc-editor.org/rfc/rfc5321.html#section-4.1.2), [6531 §3.3](https://www.rfc-editor.org/rfc/rfc6531.html#section-3.3) | SMTP の `Mailbox` と拡張規則。引用符、ドメイン、アドレスリテラルを含む。配達可能性は問わない |
| `regex` | [Validation §§4.3, 7.3.8](https://json-schema.org/draft/2020-12/json-schema-validation#section-7.3.8), [ECMA-262 §21.2](https://262.ecma-international.org/11.0/#sec-patterns) | パターンの構文と `pattern` の部分一致検索を分ける。必須の部分集合と推奨範囲を記録。後方参照は一般の正規言語を超える |

### 一段深くたどる

1. `idn-email` は [6531 §3.3](https://www.rfc-editor.org/rfc/rfc6531.html#section-3.3) の `=/` で元の規則を拡張する。局所部は [5322 §3.2.3](https://www.rfc-editor.org/rfc/rfc5322.html#section-3.2.3) の `atext` と [6532 §3.1](https://www.rfc-editor.org/rfc/rfc6532.html#section-3.1) の `UTF8-non-ascii` を経て 3629 に戻る。ここではオクテット単位の規則を Unicode 文字に直接適用できない。
2. ドメイン側には [U-label](https://www.rfc-editor.org/rfc/rfc5890.html#section-2.3.2.1)、[NFC](https://www.unicode.org/reports/tr15/)、[Punycode](https://www.rfc-editor.org/rfc/rfc3492.html)、[コードポイントの分類と文脈](https://www.rfc-editor.org/rfc/rfc5892.html)、[双方向文字の条件](https://www.rfc-editor.org/rfc/rfc5893.html) がある。Unicode データの版と、どの条件をラベルに課すかを先に決める。これらは `idn-hostname` と共有できる。
3. 正規表現は [Core §15.1](https://json-schema.org/draft/2020-12/json-schema-core#section-15.1) と [Validation §11.1](https://json-schema.org/draft/2020-12/json-schema-validation#section-11.1) がともに第11版を挙げるが、後者のリンク先は第5.1版。調査では書誌の版を選んだ。こうした選択は自動更新しない。

### どこで止まるか

[Validation §8](https://json-schema.org/draft/2020-12/json-schema-validation#section-8) の `content*` は注釈だ。実際に復号する章なら [MIME 転送符号化](https://www.rfc-editor.org/rfc/rfc2045.html)、[メディア型](https://www.rfc-editor.org/rfc/rfc2046.html)、[Base64](https://www.rfc-editor.org/rfc/rfc4648.html) の条件が要る。[`+json`](https://www.rfc-editor.org/rfc/rfc6839.html#section-3.1) や [リンクによるスキーマの発見](https://json-schema.org/draft/2020-12/json-schema-core#section-9.5.1.1) も、与えられた二つの文書の合否とは独立に調べられる。

[UTF-8、パーセント復号、URI の解決](addresses.ja.md)は `$ref` の既定経路につながった。**次の候補**は、URI の導出から構成要素を一意に取り出す証明。暦・UUID・IP では反例に基づく移植手順を磨ける。IDNA と正規表現は、版と対象範囲を明示して独立に進められる。
