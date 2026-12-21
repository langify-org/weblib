# 条文を Lean に移す

[地図](README.ja.md) · [English](porting.md) · [レビューの観点](../principles.ja.md)

一つの節を選び、**何を観測すれば、正しい扱いと間違った扱いを区別できるか**を書く。たとえば `/01` は正しい JSON Pointer である。キー `01` を持つオブジェクトからは値を取り出せる。配列の添字には使えない。この三つの事実を分けて書くと、必要な型が決まる。

## 1　条文の形から定義を選ぶ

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

## 2　ABNF があるとき

Lean 4.37.1 で `lake build Weblib Abnf.Notation Abnf.Decision` を実行する。次のブロックは単独で `lake env lean --stdin` に渡せる。[RFC 6901 §4](https://www.rfc-editor.org/rfc/rfc6901.html#section-4) の配列添字を使う。

```lean
import Abnf.Notation
import Abnf.Witness
open Abnf

def grammar : Grammar := abnf% r#"
  array-index = %x30 / ( %x31-39 *(%x30-39) )
"#

example : Accepts grammar "array-index" ("10".toList.map Char.toNat) := by
  prove_abnf

example : ¬Accepts grammar "array-index" ("01".toList.map Char.toNat) := by
  prove_abnf
```

- **転記**　[`abnf%`](../../Spec/Abnf/Notation.lean) は規則を Lean のデータに展開する。`#print grammar` で展開結果を確認する。RFC のヘッダー、改ページ、解説文は取り除く。行に共通する字下げを除き、さらに深い字下げは継続行として扱う。
- **終端の単位**　[`Derives`](../../Spec/Abnf.lean) は `List Nat` 上の関係。文字単位では `Char.toNat`、バイト単位では `ByteArray` の各オクテットを使う。`"京"` は前者で一つ、UTF-8 では三つの終端になる。文字を使う証明には [`Matches`](../../Spec/Abnf/Characters.lean) がある。
- **証拠**　[`prove_abnf`](../../Spec/Abnf/Witness.lean) が受理と拒否の両方を扱う。既定の探索深さは 16。`prove_abnf 24` で変更できる。深さの指定は仕様に現れない。
- **規格の外側**　文字列リテラルは既定で ASCII 大小文字を区別しない。`%s` は区別する。JSON の `true` は小文字だけなので、RFC 8259 §3 の数値列を勝手に `"true"` に置き換えると、誤って `TRUE` を受理する。

対応するのは [RFC 5234 §§2–4](https://www.rfc-editor.org/rfc/rfc5234.html#section-2) と [RFC 7405](https://www.rfc-editor.org/rfc/rfc7405.html) の規則名、前方・再帰参照、選択、連接、グループ、省略、反復、数値の列と範囲、文字列、コメント、同一ブロック内の `=/`。付録 B.1 の基本規則は必要な分だけ補う。参照未解決、重複、逆転した範囲、`<prose-val>` は展開時に拒否する。外部規則はブロックに含めるか、別の命題として合成する。HTTP 固有の `#` 拡張も別途解釈が要る。

**なぜ拒否まで証明できるか。** 深さの上限に達した枝に対し、両極端の仮定で同じ探索を行う。

| 目的 | 打ち切った先で許す読み方 | 証明できること |
| --- | --- | --- |
| 受理 | 何も導出できない | それでも語全体を読めたら、真の導出がある（`witness`） |
| 拒否 | 空も含む任意の接頭辞を読める | それでも語全体を読めなければ、導出は存在しない（`reject`） |

どちらの証明も得られなければ結論は保留する。有限導出は必ずある深さで見つかる（`derives_iff`）。一方、[`x = x`](../../examples/Abnf.lean) には有限導出が一つもないのに、拒否のための探索はどの深さでも空語を候補に残す。こうした場合には帰納法や `arrayIndex_iff` のような特徴付けが要る。

**信頼の境界**　ABNF の読取器は移植補助で、正しい転記を証明したパーサーではない。カーネルが検査する対象は展開後の文法に対する定理だ。[テスト](../../examples/Abnf.lean)は独立に書いた期待構文木と `rfl` で照合する。探索は選択肢をすべて残すため、曖昧な文法や空語を繰り返す文法では高価になる。先行研究に [Coglio の ABNF 形式化と検証済みパーサー](https://alessandrocoglio.info/vstte-2018.pdf) と [ACL2 の defgrammar](https://acl2.org/doc/index-seo.php?xkey=ABNF____ABNF) がある。

### 文法から型とパーサーを得る

上の規則を [JSON Pointer の文法](../../Spec/JsonPointer/Grammar.lean)から直接使ってみる。添字は単独の `0` か、非ゼロの先頭桁と残りの桁の組だ。`index.Value` を展開すると、その二通りがそのまま型になる。

```lean
import Abnf.Codec
import JsonPointer.Grammar
open Abnf

def index := codec JsonPointer.grammar "array-index"

example : index.Value = Sum (Codec.Terminal 48 48)
    (Codec.Terminal 49 57 × List (Codec.Terminal 48 57)) := rfl

example (w) : (index.parse w).isSome ↔ Accepts JsonPointer.grammar "array-index" w :=
  index.parse_iff

example (w v) (h : index.parse w = some v) : index.render v = w :=
  index.render_parse h

#eval (index.parse [49, 48]).map index.render  -- some [49, 48]
#eval (index.parse [48, 49]).isSome           -- false
```

[`codec`](../../Spec/Abnf/Codec.lean) は定義を生成する外部ツールを使わず、Lean の関数として文法を解釈する。`rfl` は導いた型と手で書いた型が定義上同じことを確認する。

| ABNF | Lean の型 |
| --- | --- |
| 空語、数値範囲 | `Unit`、`Terminal lo hi`（上下限の証拠を持つ自然数） |
| `a / b`、`a b` | `Sum A B`、`A × B` |
| `[a]`、`*a`、`4a` | `Option A`、`List A`、`Vector A 4` |
| その他の反復 | [`Series`](../../Spec/Abnf/Codec/Repetition.lean)（長さの制約を満たすリスト） |
| 規則名 | 参照先の型 |

[`Codec`](../../Spec/Abnf/Codec/Basic.lean) の各構成子は型、出力、接頭辞の読み取り、証明を一緒に組み立てる。規則ごとに証明を書き直す必要はない。

- `parse_iff` は受理と文法の一致、`render_iff` は出力できる語と文法の一致を全入力で保証する。
- `render_parse` は読めた語を一字も変えず復元する。大小文字の違いも残る。
- 逆向きの `parse_render` には出力の単射性が要る。`%x41 / %x41` は左右の枝が同じ語を出力できる。連接に必要な候補を残し、語全体を読めた候補の先頭を返す。規格上の優先順位をこの実装の順序から推論してはいけない。

**自分で書く部分**　[日付](../../examples/Porting/Date.lean)では桁数から区切り方が一意だと示し、得られた三つのベクトルを暦の規則に渡す。`2025-02-29` は構文を満たしても日付を表さない。[JSON Pointer](../../Spec/JsonPointer/Derived.lean) では各枝を文字に解釈する。`Derived.agree` はすべての Lean 文字列で、既存の復号器とキー列も拒否も一致することを示す。

**対象範囲**　開始規則から到達する参照が有限に展開できる場合に使う。`codec?` の `none` は規則の欠落や再帰で型を組み立てられなかったことを表す。構築後の `parse` の `none` はその入力の拒否を表す。反復の長さに固定上限はない。曖昧な文法では候補数が急増しうる。外部入力に対する時間・メモリ上限は証明に含まない。

### すべての入力を判定したいとき

参照先を有限回で展開できる文法なら、例を一つずつ証明する手間も減らせる。[RFC 3986 §3.2.3](https://www.rfc-editor.org/rfc/rfc3986.html#section-3.2.3) を例に取る。

```lean
import Abnf.Notation
import Abnf.Decision
open Abnf

def port : Grammar := abnf% "port = *DIGIT"
theorem covered : Covered port "port" 8 := by decide +kernel

example (word : List Nat) :
    check port "port" 8 covered word = true ↔ Accepts port "port" word :=
  check_iff
```

ここでの 8 は文法を展開する予算。上の `prove_abnf 8` とは対象が違う。`Covered` は規則ごとに一度だけ証明する。短すぎるとその証明が通らない。成功すると [`bound`](../../Spec/Abnf/Decision.lean) が入力長から十分な探索深さを計算し、`check_iff` が**全入力**に対して合否の両方向を保証する。

反復本体が空語を含んでもよい。必要な回数を満たせば、残る空語は取り除ける。残った各回は少なくとも一つの終端を消費するので、入力長と下限回数から上限が得られる。再帰参照で展開できない場合にも `Derives` と `prove_abnf` は使える。

[URI の文法](../../Spec/Uri/Grammar.lean)はこの手順で判定器を得た。[`excludes_sound`](../../Spec/Abnf/Alphabet.lean) も同じ文法を使い、`absolute-URI` 全体に `#` が現れないことを示す。続きは[バイト列から参照先まで](addresses.ja.md)へ。

## 3　文章だけのとき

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

## 4　文法と文章をつなぐ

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

この証明は一つの形式を扱う。同じ構造を[三形式](../../Spec/JsonSchema/Formats.lean)で共有できる。19 形式すべてを扱うプロバイダーの存在はまだ示していない。[日付](../../examples/Porting/Date.lean)では同じ文法に合う二つの文字列が、暦の規則で初めて分かれる。

## 5　レビュー用に残すもの

1. 原典の版と節、主体、入力単位、観測可能な結果を定義の直前に書く。
2. 区別すべき二例を並べる。例を関数の実行で確認したのか、命題として証明したのかも残す。
3. 必要な定義と定理だけを上位に公開する。実装があるなら、成功と失敗の両方向が仕様に合うか確かめる。
4. 未解決の参照、外部の規則、資源制限による中断を不適合と混ぜない。原文との対応を人が点検する箇所を明記する。
