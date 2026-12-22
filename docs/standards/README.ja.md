# Web 標準の依存関係

[ドキュメント](../README.ja.md) · [English](README.md) · [条文を Lean に移す](porting.ja.md) · [バイト列から参照先まで](addresses.ja.md) · [Std と Mathlib](reuse.ja.md) · [引用をたどる](references.ja.md)

Weblib では、規格の中で独立に使える概念を切り出し、複数の規格から参照できるようにしている。たとえば JSON Pointer の構文は、具体的な JSON 文書を用意しなくても定義できる。

## 規格ごとの定義と前提

| 問い | 使える定義と定理 | どこから先が別の仕事か |
| --- | --- | --- |
| どの規則を読み取れるか | [`Source.read_iff`](../../Spec/Abnf/Source.lean) は指定した版の構文に対する全解釈を列挙する。[`compile_iff`](../../Impl/AbnfLean.lean) は初期環境と基本規則を使った解決も扱う | 原典の抜粋範囲、字下げと改行の補正、外部から与える規則を確認する |
| 何が一つの語か | [`Abnf.Derives`](../../Spec/Abnf.lean) は有限導出。[`derives_iff`](../../Spec/Abnf/Witness.lean) は、有限導出と探索を結ぶ。展開可能なら [`check_iff`](../../Spec/Abnf/Decision.lean) で判定し、[`codec`](../../Spec/Abnf/Codec.lean) で型付きの構文も得られる | 原文と展開された規則の照合。指定した深さでの失敗から不適合は言えない |
| バイト列が何を表すか | [`Wire.valid`](../../Spec/JsonText/Wire.lean) と [`validate_iff`](../../Spec/Utf8.lean) が JSON、RFC 3629 の文法、Lean の判定を結ぶ。[`Text`](../../Spec/JsonText/Grammar.lean) は重複や単独サロゲートを残して木を定める | 既存の JSON 文法と RFC 8259 の ABNF を機械的に突き合わせる証明 |
| リダイレクトで何が変わるか | [HTTP の意味論](http.ja.md)は対象を解決し、307 と 308 でメソッドを維持する。取得に切り替えたときの内容用フィールドの除去を `Http.Redirect.Retains.no_content` が示す | 呼び出し元のフィールドを分類し、機微情報を確認して自動生成する行を作り直す |
| 同名のフィールド行を結合できるか | [HTTP フィールド](http.ja.md)は名前・値・順序・セクションの境界を保持する。`Http.combine_iff` が許される結合を特徴付ける | リストの定義、上限と受信方針を与える |
| イベントストリームに不正な UTF-8 があったらどうするか | [`Sse.Wire.decodes`](../../Spec/Sse.lean) は送信側の文法と受信側の復号を結ぶ。[`Sse.chunk_invariant`](../../Impl/SseLean.lean) は不正な入力にも成り立つ | 置換の規則は [Encoding Standard](sse.ja.md) に従う。最終オリジンと配信時の閉鎖状態は呼び出し側が渡す |
| 参照はどのリソースを指すか | [`Identifies.layout_iff`](../../Spec/JsonSchema/Document/Address.lean) は、文法上の URI 成分、参照解決、一度の復号でスキーマのアドレスを特徴付ける | リソースを文字列に戻しても成分が保たれる必要がある。基底の選択と索引の用意は別の段階 |
| ポインターの指す値は一意か | [`JsonPointer.Syntax`](../../Spec/JsonPointer/Grammar.lean)、[`Selects.unique` と `selects_append_iff`](../../Spec/JsonPointer.lean)。連結は選択の合成。[`static_pointer`](../../Spec/JsonSchema/Document/References.lean) は URI フラグメントの静的解決と直接の索引検索の一致 | 索引全体と木の走査が一致する定理はまだない |
| 値にすると何が消えるか | [`Model.same_domain`](../../Spec/JsonText/Model.lean) は Schema と RPC が値を得られる入力範囲の一致を導ける。[`equivalent_iff`](../../Spec/JsonSchema/Invariance.lean) は正規化済みスキーマで観測できる差を特徴付ける | 名前の重複を拒否するなど、[受信方針](../json/README.ja.md)は明示する |
| 文書が与える合否は一意か | [`Judgment.unique`](../../Spec/JsonSchema/Document.lean) と [`Flag`](../../Spec/JsonSchema/Output.lean)。参照に有限の判定がない場合もある | [文書の前提](../jsonschema/document.ja.md)に正規表現、残る形式、利用できるリソースがある |
| 応答をどこまで変えられるか | [JSON-RPC](../jsonrpc/README.ja.md) の `TextExchange`、通知の無応答、ID の相関、[順列](../../Spec/JsonRpc/Batch/Permutation.lean) | メソッド個別の意味、通信路やスケジューリング。Schema は[メソッドの一例](../../examples/Greeting.lean)で使う |

## JSON Schema の参照解決に必要な規則

`$ref` の値が `#/a%7E1b` の場合を考える。

| 調べること | 必要な規則 | この例で得られるもの |
| --- | --- | --- |
| フラグメントの復号 | [URI, UTF-8](addresses.ja.md) | `/a~1b` |
| ポインターの構文 | [JSON Pointer](porting.ja.md) | キーは `a/b` の一つ |
| JSON 内の値の選択 | [`JsonPointer.Selects`](../../Spec/JsonPointer.lean) | 対象の構文木が必要 |
| スキーマの参照先の特定 | [JSON Schema Core](../jsonschema/document.ja.md) | 基底 URI とリソースの索引が必要 |

上の 2 行は対象の文書がなくても定義できる。下の 2 行は用途によって分かれる。JSON Schema の参照解決はあらかじめ作った索引を使う。

## 参照する規格の版

- **JSON**　[RFC 8259 §§2–8](https://www.rfc-editor.org/rfc/rfc8259.html#section-2) の ABNF は [5234](https://www.rfc-editor.org/rfc/rfc5234.html)、交換時の UTF-8 は [3629 §4](https://www.rfc-editor.org/rfc/rfc3629.html#section-4) にさかのぼる。[ECMA-404](https://ecma-international.org/publications-and-standards/standards/ecma-404/) との文法の整合、Unicode の範囲、IEEE 754 で相互運用しやすい数の範囲は別々の問い。§6 からすべての数を浮動小数点に丸める義務は出ない。
- **JSON-RPC 2.0**　[§§1–2](https://www.jsonrpc.org/specification) は [RFC 4627 §2](https://www.rfc-editor.org/rfc/rfc4627.html#section-2) と RFC 2119 を参照する。4627 の最上位はオブジェクトか配列。Weblib は JSON の入口に 8259 を選ぶ。たとえば `null` 単独は構文解析に成功し、要求の形が不正なので `-32600` になる。この選択を古い版から自動的に導くことはできない。
- **JSON Schema Draft 2020-12**　[Core §8.2](https://json-schema.org/draft/2020-12/json-schema-core#section-8.2) では `$ref` を基底 URI に対して解決し、リソースとフラグメントを得る。[RFC 3986 §5](https://www.rfc-editor.org/rfc/rfc3986.html#section-5) と [6901 §6](https://www.rfc-editor.org/rfc/rfc6901.html#section-6) の境界が重要。名前付きアンカーは別に解決する。`format` を無効にしても参照解決は残る。

## 関連規格の調査

- [引用の調査](references.ja.md)では原典が参照した RFC や草案を調べられる。相互に引用する文書もあるので、Lean の依存関係は使う定義ごとに決める。
- [JSON Schema の 19 形式](formats.ja.md)は形式ごとに必要な規格をまとめている。日付のように暦が必要な形式も、UUID のように文字列の構造だけを調べる形式もある。

[Validation §8](https://json-schema.org/draft/2020-12/json-schema-validation#section-8) の `content*` は注釈だ。内容を復号するには [MIME 転送符号化](https://www.rfc-editor.org/rfc/rfc2045.html)、[メディア型](https://www.rfc-editor.org/rfc/rfc2046.html)、[Base64](https://www.rfc-editor.org/rfc/rfc4648.html) の条件が要る。[`+json`](https://www.rfc-editor.org/rfc/rfc6839.html#section-3.1) や [リンクによるスキーマの発見](https://json-schema.org/draft/2020-12/json-schema-core#section-9.5.1.1) も、与えられた二つの文書の合否とは独立に調べられる。
