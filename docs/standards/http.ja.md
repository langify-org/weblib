# HTTP の意味論

[規格の関係](README.ja.md) · [English](http.md) · [RFC 9110](https://www.rfc-editor.org/rfc/rfc9110.html) · [台帳](../../standards/inventory/rfc9110.json) · [実行例](../../examples/Http.lean)

2022 年 6 月版の仕様には `Http`、参照実装と適合証明には `HttpLean` を import する。台帳は未分類の見出しを `pendingSections` に残す。着手した範囲の結果はスコープごとに確認できる。

## フィールドセクション

[§§5–5.6.6](https://www.rfc-editor.org/rfc/rfc9110.html#section-5) で扱うフィールドは名前と値の組で、セクションはその出現順のリストである。次の例では 2 行目は `A` の値に影響しない。

```lean
import HttpLean
open Http

private def headers : Fields := [⟨"A","x, y"⟩, ⟨"B","first"⟩, ⟨"a","Z"⟩]
private def lists := fun (n : String) => n == "a"

#guard values "a" headers == ["x, y","Z"]
#guard combine lists true " " "A" headers == some (.combined "x, y, Z")
```

[行の選択](../../Spec/Http/Fields.lean)は名前の ASCII 大小文字を区別しない。`Selects.unique` と `values_iff` は名前ごとに元の出現順を保つ列が一意に決まることを示す。`SameOrder` は結合前に全ての名前でこの列を比較する。`Proxy.forward_passes` の対象は認識できないヘッダーの列で、接続固有の名前とローカルな除外設定を引数で与える。送信時の構文と重複の制限は `Sections.check` でヘッダーとトレーラーを合わせて検査する。リストを許すフィールドの定義を正しく与え、個々の値の文法は別途検査する。`Set-Cookie` は個別に保ち、`Content-Type` の重複は競合とする。

### 構文と受信処理

- [フィールドのテキスト](../../Spec/Http/Grammar.lean)は 1 文字で同じ番号の 1 オクテットを表す。`octetText` で変換し、`octetText_roundtrip` で文字コードを解釈できないバイトも含めて元に戻せる。
- `Grammar.Reads` は型付きの ABNF 導出を使う。`Grammar.parse_iff` は入力全体を読む結果の集合への所属と導出の同値を示す。異なる導出が同じ値を生むことがある。曖昧な入力では全列挙の負荷が高くなりうる。
- [ListOf](../../Spec/Http/Lists.lean) の要素には空列を受理しない生成規則を使う。引用された要素内のカンマはデータとして残す。個数制約には実際の要素だけを数える。`sender` は空要素を許さない。受信側は妥当な有限の許容数を選ぶ。`ListOf.receive` はどの許容数でも送信用の導出を受信側で使えることを示す。
- [エラー回復](../../Spec/Http/Recovery.lean)は生成と区別する。CR・LF・NUL は拒否するか一つずつ SP に置換してから前後を取り除く。`Recovers.safe` は成功した結果にこの 3 文字が残らないことを示す。ほかの禁止制御文字の保持には安全な文脈が必要になる。メッセージ上のサイズ、上限、値を失っても安全かの判断は呼び出し側が与える。

## メディアタイプ

[§8.3](https://www.rfc-editor.org/rfc/rfc9110.html#section-8.3) に沿って宣言の欠落と不正な宣言を区別する。[ContentType](../../Spec/Http/Media.lean) は欠落時に許される二つの選択肢を表す。`chooseType false` は内容の検査を無効にする。検査結果、登録簿、適用された内容符号化、MIME のパート間の改行は呼び出し側が与える。

`MediaType.Syntax` は綴り、セミコロンの位置、引用符、エスケープ、同名パラメータを保持する。`MediaType.Equivalent` は引用を解いてから小文字の型とサブタイプ、有意なパラメータを比べる。この比較方針では異なる名前の順序は問わず、同じ名前の値は順序を保つ。`charset` の値は ASCII 大小文字を同一視する。ほかの値の大小文字や有意性はメディアタイプの定義で決める。[確認済み正誤表 7419](https://www.rfc-editor.org/errata/eid7419) に従い、§8.3.2 でトークンとして文字集合名を使う箇所は `Accept-Charset` と読む。

[外部との比較](../../Interop/README.ja.md)は生成した入力を対象とする。証明が対象とするのは Lean の定義と明示した仮定である。原典との対応は別途レビューする。
