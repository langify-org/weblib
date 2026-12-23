# ABNF の文法から型とパーサーを導く

[ドキュメント](../README.ja.md) · [移植ガイド](porting.ja.md) · [English](abnf.md) · [文法の定義](../../Spec/Abnf.lean)

RFC 6901 §4 は配列の添字に `0` や `10` を許し、`01` を許さない。この規則は ABNF という文法の記法で書かれている。Weblib では同じ文法を三つの目的に使える。

| 目的 | 使うもの | 前提と限界 |
| --- | --- | --- |
| 特定の入力について証明する | `prove_abnf` | 再帰も扱える。探索で結論が出ない場合がある |
| 構文を型付きの値に変換する | `codec` | 到達する参照を有限回で展開できる |
| 任意の入力の合否を決める | `check` | 展開に必要な深さが十分であることを `Covered` で示す |

[RFC 6901 のコードに適用される条件](../../THIRD_PARTY_NOTICES.md#rfc-6901)

## 1　規則を転記して二つの例を確かめる

例は [RFC 6901 §4](https://www.rfc-editor.org/rfc/rfc6901.html#section-4) の配列添字。各コード例を別々のファイルに保存し、リポジトリのルートで `lake lean ファイル名.lean` を実行する。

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

最初の規則では `%x30` が文字 `0` の符号、`%x31-39` が `1` から `9` の範囲。`/` は選択、`*` は直後の要素を 0 回以上繰り返すことを表す。

- **転記**　[`abnf%`](../../Spec/Abnf/Notation.lean) は規則を Lean のデータに展開する。`#print grammar` で展開結果を確認する。RFC のヘッダー、改ページ、解説文は取り除く。行に共通する字下げを除き、さらに深い字下げは継続行として扱う。
- **終端の単位**　[`Derives`](../../Spec/Abnf.lean) は `List Nat` 上の関係。文字単位では `Char.toNat`、バイト単位では `ByteArray` の各オクテットを使う。`"京"` は前者で一つ、UTF-8 では三つの終端になる。文字を使う証明には [`Matches`](../../Spec/Abnf/Characters.lean) がある。
- **証拠**　[`prove_abnf`](../../Spec/Abnf/Witness.lean) が受理と拒否の両方を扱う。既定の探索深さは 16。`prove_abnf 24` で変更できる。深さの指定は仕様に現れない。
- **大小文字**　文字列リテラルは既定で ASCII 大小文字を区別しない。`%s` は区別する。JSON の `true` は小文字だけなので、RFC 8259 §3 の数値列を `"true"` に置き換えると、誤って `TRUE` を受理する。

### 探索の打ち切りと拒否の証明

探索を打ち切った先の扱いを変えると、受理と拒否のそれぞれについて証明できる場合がある。

| 目的 | 打ち切った先で許す読み方 | 証明できること |
| --- | --- | --- |
| 受理 | 何も導出できない | それでも語全体を読めたら、真の導出がある（`witness`） |
| 拒否 | 空も含む任意の接頭辞を読める | それでも語全体を読めなければ、導出は存在しない（`reject`） |

どちらの証明も得られなければ結論は保留する。有限導出は必ずある深さで見つかる（`derives_iff`）。一方、[`x = x`](../../examples/Abnf.lean) には有限導出が一つもないのに、拒否のための探索はどの深さでも空語を候補に残す。こうした場合には帰納法や `arrayIndex_iff` のような特徴付けが要る。

## 2　文法から型とパーサーを得る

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

### 文法に意味を与える

[日付](../../Spec/FullDate.lean)では桁数から区切り方が一意だと示し、得られた三つのベクトルを暦の規則に渡す。`2025-02-29` は構文を満たしても日付を表さない。[JSON Pointer](../../Spec/JsonPointer/Derived.lean) では各枝を文字に解釈する。`Derived.agree` はすべての Lean 文字列で、既存の復号器とキー列も拒否も一致することを示す。

### 構築時の失敗と解析時の失敗

開始規則から到達する参照が有限に展開できる場合に使う。`codec?` の `none` は規則の欠落や再帰で型を組み立てられなかったことを表す。構築後の `parse` の `none` はその入力の拒否を表す。反復の長さに固定上限はない。曖昧な文法では候補数が急増しうる。外部入力に対する時間・メモリ上限は証明に含まない。

### 文字とオクテットを区別して反復を読む

[`Derives.seq_map_iff` と `Derives.rep_map_iff`](../../Spec/Abnf.lean) は終端番号への符号化を引数に取り、元の入力を保ったまま各出現に分解する。各出現の読み方が決まれば、`Derives.repeats_iff` が上下限と結果の列を結ぶ。読み方は関係でよく、複数の意味や空語を許せる。`Repeats.spells` を使えば、有効な要素の表記の連結として特徴付けられる。

[空語の例](../../examples/Abnf.lean)では、下限が正でも空語だけを繰り返せる。[UTF-8](../../Spec/Utf8.lean) では元のバイト列、[JSON Pointer](../../Spec/JsonPointer/Grammar.lean) では文字列に同じ定理を使う。[HTTP のリスト文法](../../Spec/Http/ListGrammar.lean)では、送信者の空要素禁止や受信側の要素数検査がさらに必要になる。

## 3　すべての入力を判定したいとき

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

[ASCII の十進数字](../../Spec/Abnf/Decimal.lean)は、どこまで共有できるかの一例だ。URI のポートは空でもよい（`*DIGIT`）。[SSE の待ち時間](sse.ja.md)には 1 桁以上が必要で、先頭のゼロを許す。JSON Pointer の配列添字は、`0` 一文字のときだけ先頭のゼロを許す。各構文を確認した後の桁の計算は三者で共有できる。

## 厳密な構文と抜粋の扱い

[原文の文法](../../Spec/Abnf/Source/Syntax.lean) は [RFC 5234 §4](https://www.rfc-editor.org/rfc/rfc5234.html#section-4) に対応します。`.rfc7405` では [RFC 7405](https://www.rfc-editor.org/rfc/rfc7405.html) の接頭辞も使えます。たとえば末尾が CRLF の `x = %s"A"` は新版だけが受理し、大文字の A だけに一致します。接頭辞を省略した場合と `%i` の場合は位置ごとに ASCII の大小文字を無視します。

| 入口 | 保証 |
| --- | --- |
| [Source.read](../../Spec/Abnf/Source.lean) | `read_iff` により結果に含まれる定義列と、入力全体に対する `Reads` の解釈が一致します。空行とコメント行は定義を追加しません。入力は 1 行以上で、最終行にも CRLF が必要です |
| [Source.compile](../../Decide/AbnfDecide.lean) | `compile_iff` により初期環境に定義を順に適用し、`=/` と基本規則を処理した結果が `Compiles` と一致します。閉じた文法では未解決の名前、定義の重複、逆転した範囲を認めません |
| [abnf%](../../Spec/Abnf/Notation.lean) | 初期環境は空です。`Reader.read_sound` は共通の字下げを除いて改行を補正した**後**のソースについて、選んだ展開が仕様を満たすことを保証します |

`<date as text>` などの prose-val は括弧を含む名前への外部参照として保存します。意味を知る側が初期環境にその名前と式を渡します。構文解析だけならこの束縛は不要です。

[探索の完全性](../../Spec/Abnf/Source/Form.lean) は入れ子ごとに区切り文字が必要なことを使います。入力長で十分なのは原文の括弧の深さです。記述された文法の再帰にはこの制限を置きません。規格の転記や抜粋の選び方は人が確認します。[付録 B.1 の照合](../../examples/Abnf.lean) と [Python との比較](../../Interop/README.ja.md) も参照してください。

先行研究に [Coglio の ABNF 形式化と検証済みパーサー](https://alessandrocoglio.info/vstte-2018.pdf) と [ACL2 の defgrammar](https://github.com/acl2/acl2/blob/27780f131da24df83524306f75f92d671f8adacc/books/projects/abnf/grammar-definer/defgrammar-doc.lisp) がある。
