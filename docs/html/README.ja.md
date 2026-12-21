# HTML の綴りからトークンまで

[Weblib](../../README.ja.md) · [English](README.md) · [原典と定理の対応](../standards/claims/html.json)

同じ `/` でも、`<img src=a/>` では属性値の一部になり、`<img src=a />` ではタグの区切りになる。著者向けの条件と、ブラウザーがエラー後も読み進む手順を別々に定義している。

~~~lean
import HtmlLean

#eval HtmlLean.tokenize "<img src=a/>"
#eval HtmlLean.tokenize "<img src=a />"
#eval HtmlLean.leading "<!doctype html><title>Weblib</title>"
~~~

[実行例](../../examples/HtmlSyntax.lean)には、それぞれの期待値の検査もある。`leading` が扱うのは `in head` に入るまでで、タイトルの中身はまだ木に追加しない。

## どこまで確かめたか

| [固定版の HTML][spec] | Lean で扱う範囲 |
|---|---|
| §13.1 著者向け構文 | [文書の並び、DOCTYPE、テキスト、コメント、CDATA、処理命令](../../Spec/Html/Syntax.lean)の条件を定義した。[開始タグ](../../Impl/HtmlLean/Syntax.lean)では、既知の要素と属性の元の綴りを受け取り、引用符、空白、曖昧な `&`、重複、末尾の `/` の判定と定義の同値を証明した。[タグの省略](../../Spec/Html/Syntax/Omission.lean)は親や隣接ノードを引数に取る。 |
| §§13.1.4, 13.2.5.77–84, 13.5 文字参照 | [表の検査](../../Spec/Html/EntityTable.lean)と[復号の証明](../../Impl/HtmlLean/Reference.lean)がある。2,231 件の名前を検査し、最長一致と正しい 3 形式の復号を証明した。数値参照は桁が増えても 0x110000 で計算を打ち切れる。 |
| §§13.2.3.5, 13.2.5 字句解析 | [遷移と実行関係](../../Spec/Html/Tokenizer.lean)に対する[実行器](../../Impl/HtmlLean/Tokenizer.lean)の同値性と一意性、改行正規化の冪等性を証明した。84 個の状態節を台帳に結び、再消費や文字参照の一部は同じステップで進める。原文と個々の遷移の対応にはレビューと外部テストを使う。 |
| §13.2.6 木構築 | [冒頭の 3 モード](../../Spec/Html/Tree/Initial.lean)で、文書モードと暗黙の html・head 要素などを扱う。[実行器](../../Impl/HtmlLean/Tree.lean)は EOF で終わる列について `in head` に達し、未処理のトークンを残す。[暗黙の終了タグ](../../Spec/Html/Tree/Implied.lean)は独立に、スタックの先頭から対象の要素だけを取り除く。 |
| §13.3 エスケープ | [本文と二重引用符で囲んだ属性値の往復](../../Impl/HtmlLean/Escape.lean)を証明した。`CleanText` は NUL、CR、非文字と許可されない制御文字を除く。`tokenize_title_attribute` は `<p title="…">` の先頭から読む。 |

字句解析器への入力は復号済み Unicode スカラー列。エラー位置は改行正規化後の 0 始まりのスカラー位置で表す。`tokenize` 単体では `<title>` を読んでも RCDATA に切り替わらない。初期モード、直前の開始タグ、外来コンテンツの判定を呼び出し側から与えられる。属性の局所検査だけでは不正な数値参照や要素固有の制約は判定できない。

HTML 全体は未完。バイト列の符号化判定、木構築の残りと字句解析器へのフィードバック、要素別の内容モデル、DOM、スクリプト実行、完全な直列化、レンダリングなどが残る。台帳に節へのリンクがあるだけでは、その節のすべての規則を証明したことにはならない。

## 重複時に残る属性

`<div id=a ID=b Id=c>` の三つの属性名はすべて重複する。エラー後も処理を続ける字句解析器は `id=a` を残し、重複を 2 回報告する。残った属性だけを見ると `<div id=a>` と区別できない。そこで元の出現順を保存する。

| 問い | 形式化した性質 |
|---|---|
| [§13.1.2.3][attrs] の綴りの条件を満たすか | [ValidName](../../Spec/Html/Name.lean) は空の名前、制御文字、非文字、空白を含む 6 文字を除外する。[Unique](../../Spec/Html/Name.lean) は出現ごとに [ASCII の大文字小文字を区別せず][ascii]名前を比較する。 |
| [§13.2.5.33][state] でどこまで読むか | [Reads](../../Spec/Html/NameState.lean) は `=` を消費し、空白、`/`、`>`、EOF は次の状態で読み直す。結果に残した元の文字列から、変換後の名前と文字ごとのエラー列を求める。 |
| どの属性がタグに残るか | [Resolves](../../Spec/Html/Attributes.lean) は名前が確定するたびに保持か重複を記録する。`first` は最初の値の保存、`distinct` は出力の名前の一意性、`count` は保持数と重複数の和が入力数に等しいことを示す。 |
| 結果をもう一度処理するとどうなるか | `Recovery.stable` により、元に不正な名前があっても、残った属性が同じ順で保持され、重複は発生しない。 |

任意の位置で起きることも証明できる。`Recovery.decision` によれば、ある属性が重複として取り除かれるのは、それより前に同じ変換済みの名前がある場合に限る。前の属性の値にも、後続の属性にも依存しない。

## 書き手と読み手の規則をつなぐ

~~~lean
import HtmlLean
open Html HtmlLean

example {xs : List Attribute} (h : ∀ a ∈ xs, ValidName a.name) :
    duplicates (recover xs) = [] ↔ unique xs = true :=
  agree h
~~~

[証明](../../Impl/HtmlLean/Attributes.lean)の鍵は `tokenKey_eq`。綴りの条件を満たす名前では、字句解析器が作る名前と著者向けの比較に使うキーが一致する。一般には U+0000 が U+FFFD に変わるため、この 2 文字からそれぞれなる異なる名前が重複しうる。また、綴りの条件だけでは適合性を保証できない。[例](../../examples/Html.lean)にあるように、`<` はこの条件を通るが、字句解析時にエラーになる。

## 再現方法

~~~sh
bash tests/check.sh proofs
lake build htmlSuite
python3 -IB Interop/Html/compare.py
python3 tools/standards.py verify
python3 tools/html_snapshot.py /path/to/snapshot.html --index
~~~

[比較器](../../Interop/Html/compare.py)は [html5lib の固定版][fixture]の字句解析 13 ファイルを取得し、SHA-256 を照合する。Nix では `WEBLIB_HTML_SUITES` に各スイート ID をファイル名にしたディレクトリを渡す。[変換器](../../Interop/Html/Tokenizer.lean)は入力全体を Lean に渡す。出力では連続する文字をまとめ、EOF を省き、比較時に位置を 1 始まりの行と UTF-16 の列に変換する。

- 初期状態ごとに実行し、7,026 件でトークン、エラーの種類、順序、位置がすべて一致した。文字参照の 3 ファイル 4,626 件を含む。
- `test3.test` の 16 件は `<?a a` などが途中で終わる。エラーの種類と出力は一致するが、位置は[処理命令のデータ状態][pi]で EOF を読んだ位置と、テスト側の最初の空白の位置で異なる。比較器は入力と両方の位置を検査し、別に集計する。
- 単独サロゲート 4 件は Lean の `Char` の範囲外。XML 互換出力用の `xmlViolation.test` は対象外。

`verify` は[採用版](../standards/sources/html.json)と文字参照表・DOCTYPE 識別子表を照合する。`--index` は同じ単一ページ版の番号付き見出し 1,226 件と、各節を直接参照する規則 ID を TSV で出す。`--write` は採用版のハッシュを確認してから両方の表を再生成する。

[attrs]: https://html.spec.whatwg.org/commit-snapshots/a1476ddbbc67f1aab643300833a1d7c2ba9068d6/#attributes-2
[state]: https://html.spec.whatwg.org/commit-snapshots/a1476ddbbc67f1aab643300833a1d7c2ba9068d6/#attribute-name-state
[ascii]: https://infra.spec.whatwg.org/commit-snapshots/c2d734035beca82816ad108e94051b6b2047c539/#ascii-case-insensitive
[fixture]: https://github.com/html5lib/html5lib-tests/tree/c5495c539ca8a79c3c5107f5f14010bcff9a35d5/tokenizer
[spec]: https://html.spec.whatwg.org/commit-snapshots/a1476ddbbc67f1aab643300833a1d7c2ba9068d6/#syntax
[pi]: https://html.spec.whatwg.org/commit-snapshots/a1476ddbbc67f1aab643300833a1d7c2ba9068d6/#processing-instruction-data-state
