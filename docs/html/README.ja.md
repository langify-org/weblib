# HTML の綴りから文書ツリーまで

[Weblib](../../README.ja.md) · [English](README.md) · [原典と定理の対応](../standards/claims/html.json)

`<title><b>&amp;</title><b>x` に含まれる最初の `<b>` はタイトルの文字列の一部で、次の `<b>` は要素を開く。木構築器が `title` を開くと、次の文字を読む前に字句解析器を RCDATA に切り替える。このため `&amp;` は `&` に戻り、`<b>` は文字列のまま残る。

~~~lean
import HtmlLean

#eval (HtmlLean.parse "<title><b>&amp;</title><b>x").dom
#eval (HtmlLean.parse "<tr><td>x" {context := some {name := "table"}}).dom
~~~

2 つ目の結果は、暗黙の `tbody` の下に `tr`、`td`、文字 `x` が続く断片になる。呼び出し元の `table` 自体は含まない。[実行例](../../examples/HtmlParser.lean)で木の形を検査できる。

## 文書と断片の読み方

- [`HtmlLean.parse`](../../Impl/HtmlLean/Parser.lean) は既定で文書を読む。断片の場合は `context` に要素名、属性、名前空間（`.html`、`.svg`、`.math`）を渡す。祖先にフォームがあれば `formAncestor := true`、呼び出し元の文書モードは `settings.initialMode` で指定できる。
- `result.tree` はノード番号、開いている要素のスタック、書式要素のリストなどを保持する。`result.dom` は文書または断片の子を順に並べた `Option (List Html.Parser.Dom)`。テンプレートには専用の内容断片がある。`selectedcontent` は解析終了時の属性と子から計算する。参照が壊れている場合や、走査の深さがノード総数を超えた場合には投影が失敗しうる。
- 字句解析の診断は `result.diagnostics`、木構築冒頭のエラーは `result.tree.leading.errors`、それ以降のエラーは `result.tree.errors`（新しい順）にある。エラーから回復しても木を返す。
- `scripting := true` で `noscript` の扱いが変わる。`parse` はスクリプトを実行しない。ホスト側で効果を与える場合は `HtmlLean.resume (.start input {scripting := true})` を使う。文書中のテンプレート外で HTML の `script` が閉じると `.script node k` を返す。`k.write text` は改行を正規化した文字列を未読部分の先頭に置く。続きは `HtmlLean.resume` に渡す。EOF では `.finished result` を返す。

## タグの綴りと単独の字句解析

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
| §§13.2.4, 13.2.6 木構築 | [冒頭の 3 モード](../../Spec/Html/Tree/Initial.lean)を[挿入モードの分岐](../../Spec/Html/Parser/Dispatch.lean)につないだ。[探索範囲](../../Spec/Html/Parser/Stack.lean)、[暗黙の終了タグ](../../Spec/Html/Tree/Implied.lean)、[ノードの移動と親子関係](../../Spec/Html/Parser/Links.lean)を証明した。[表の挿入先](../../Spec/Html/Parser/Tables.lean)、[書式要素の復元](../../Spec/Html/Parser/Formatting.lean)、[外来コンテンツ](../../Spec/Html/Parser/Foreign.lean)も扱う。 |
| §§13.2.5–6, 13.4 連携と断片 | 同じトークンの[再処理が必ず停止する](../../Spec/Html/Parser/Progress.lean)。[遷移規則](../../Spec/Html/Parser.lean)は字句解析器の出力を順にすべて処理してから次の入力を読む。有限の入力について `HtmlLean.parse_iff` が実行器との同値を、`Runs.unique` が一意性を示す。`title_feedback` はタイトルを開く際の切り替えを証明する。 |
| §§13.2.3, 13.2.6.4.8 中断と再開 | [中断](../../Spec/Html/Parser/Session.lean)は未読部分を厳密に短くする。ホストが状態を変えずに続きを処理した結果は、一度に読んだ結果と一致する。`HtmlLean.resume_iff` が[実行器](../../Impl/HtmlLean/Session.lean)と中断規則を結ぶ。 |
| §§4.10.7, 4.10.10, 4.10.17 選択内容 | [単一選択の証明](../../Spec/Html/Parser/Selection.lean)は、明示的に選択された候補があれば最後のものが優先されることを示す。ユーザー操作や変更のタイミングは対象外。 |
| §13.3 エスケープ | [本文と二重引用符で囲んだ属性値の往復](../../Impl/HtmlLean/Escape.lean)を証明した。`CleanText` は NUL、CR、非文字と許可されない制御文字を除く。`tokenize_title_attribute` は `<p title="…">` の先頭から読む。 |

字句解析器への入力は復号済み Unicode スカラー列。エラー位置は改行正規化後の 0 始まりのスカラー位置で表す。`tokenize` 単体では `<title>` を読んでも RCDATA に切り替わらない。初期モード、直前の開始タグ、外来コンテンツの判定を呼び出し側から与えられる。属性の局所検査だけでは不正な数値参照や要素固有の制約は判定できない。

HTML 全体は未完。原文の各分岐への適合、エラーの網羅、解析結果が常に循環のない木になることには追加の検証が必要。バイト列からの符号化判定、要素別の内容モデル、一般の DOM 操作、サニタイザー、カスタム要素、宣言的 Shadow DOM、JavaScript 実行、完全な直列化、レンダリングなども残る。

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
lake build htmlSuite htmlTreeSuite
python3 -IB Interop/Html/compare.py
python3 -IB Interop/Html/tree.py
python3 tools/standards.py verify
python3 tools/html_snapshot.py /path/to/snapshot.html --index
~~~

[木の比較器](../../Interop/Html/tree.py)は [WPT の木構築データ][wpt] 62 ファイルを[コミットと SHA-256](../../tests/wpt-html/upstream.json)で固定する。ローカルでは `WEBLIB_HTML_TREES` に同名の `.dat` ファイルが入ったディレクトリを指定できる。

- 文書 1,767 件と断片 206 件を、指定がない場合はスクリプトの有効・無効の両方で実行した。全 3,904 通りで期待される木と一致し、切り離されたノードも含めて親子の参照が双方向に一致した。
- 3,898 通りは `parse` を直接使う。残る 6 通りは[テスト専用のホスト](../../Interop/Html/HtmlTestHost.lean)で文字列の書き込みと限られた DOM 操作を読み取り、解析を再開する。未対応の操作があれば失敗する。木構築エラーの件数や位置はこの比較には含まない。

[比較器](../../Interop/Html/compare.py)は [html5lib の固定版][fixture]の字句解析 13 ファイルを取得し、SHA-256 を照合する。Nix では `WEBLIB_HTML_SUITES` に各スイート ID をファイル名にしたディレクトリを渡す。[変換器](../../Interop/Html/Tokenizer.lean)は入力全体を Lean に渡す。出力では連続する文字をまとめ、EOF を省き、比較時に位置を 1 始まりの行と UTF-16 の列に変換する。

- 初期状態ごとに実行し、7,026 件でトークン、エラーの種類、順序、位置がすべて一致した。文字参照の 3 ファイル 4,626 件を含む。
- `test3.test` の 16 件は `<?a a` などが途中で終わる。エラーの種類と出力は一致するが、位置は[処理命令のデータ状態][pi]で EOF を読んだ位置と、テスト側の最初の空白の位置で異なる。比較器は入力と両方の位置を検査し、別に集計する。
- 単独サロゲート 4 件は Lean の `Char` の範囲外。XML 互換出力用の `xmlViolation.test` は対象外。

`verify` は[採用版](../standards/sources/html.json)と文字参照表、DOCTYPE 識別子表、SVG の大文字・小文字の補正表（要素名 37 件、属性名 58 件）を照合する。`--index` は同じ単一ページ版の番号付き見出し 1,226 件と、各節を直接参照する規則 ID を TSV で出す。`--write` は採用版のハッシュを確認してから各表を再生成する。

[attrs]: https://html.spec.whatwg.org/commit-snapshots/a1476ddbbc67f1aab643300833a1d7c2ba9068d6/#attributes-2
[state]: https://html.spec.whatwg.org/commit-snapshots/a1476ddbbc67f1aab643300833a1d7c2ba9068d6/#attribute-name-state
[ascii]: https://infra.spec.whatwg.org/commit-snapshots/c2d734035beca82816ad108e94051b6b2047c539/#ascii-case-insensitive
[fixture]: https://github.com/html5lib/html5lib-tests/tree/c5495c539ca8a79c3c5107f5f14010bcff9a35d5/tokenizer
[spec]: https://html.spec.whatwg.org/commit-snapshots/a1476ddbbc67f1aab643300833a1d7c2ba9068d6/#syntax
[pi]: https://html.spec.whatwg.org/commit-snapshots/a1476ddbbc67f1aab643300833a1d7c2ba9068d6/#processing-instruction-data-state
[wpt]: https://github.com/web-platform-tests/wpt/tree/8746bafe086e036b5e5be028ac200e4a595ef3d0/html/syntax/parsing/resources
