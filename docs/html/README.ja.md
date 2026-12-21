# どの属性が残るか

[Weblib](../../README.ja.md) · [English](README.md) · [原典と定理の対応](../standards/claims/html.json)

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

[証明](../../Impl/HtmlLean.lean)の鍵は `tokenKey_eq`。綴りの条件を満たす名前では、字句解析器が作る名前と著者向けの比較に使うキーが一致する。一般には U+0000 が U+FFFD に変わるため、この 2 文字からそれぞれなる異なる名前が重複しうる。また、綴りの条件だけでは適合性を保証できない。[例](../../examples/Html.lean)にあるように、`<` はこの条件を通るが、字句解析時にエラーになる。

## 範囲と確かめ方

属性名状態への入力は前処理後の Unicode スカラー列。前の状態で名前の先頭が既に設定された場合、その部分は呼び出し側で扱う。`recover` は一つのタグについて、変換前の名前と別途与えた値の列を受け取り、エラー後も処理を続ける場合を扱う。タグ全体の解析、要素ごとの属性制約、値の復号、DOM の構築は範囲外。

~~~sh
lake build HtmlLean
lake env lean examples/Html.lean
python3 -IB Interop/Html/compare.py
~~~

最後のコマンドは [html5lib の固定事例][fixture] `<x x=1 x=2 X=3>` について、値と 9 列目・13 列目の重複エラーを照合する。テスト資料はダウンロードするか `WEBLIB_HTML_SUITE` のファイルを使い、ハッシュを確認する。簡単なタグの外形、フィールドの分割、列番号の計算は[照合用コード](../../Interop/Html/Attributes.lean)が担い、証明の対象外。規格管理のレポートは証明検査だけを実行する。

[attrs]: https://html.spec.whatwg.org/commit-snapshots/a1476ddbbc67f1aab643300833a1d7c2ba9068d6/#attributes-2
[state]: https://html.spec.whatwg.org/commit-snapshots/a1476ddbbc67f1aab643300833a1d7c2ba9068d6/#attribute-name-state
[ascii]: https://infra.spec.whatwg.org/commit-snapshots/c2d734035beca82816ad108e94051b6b2047c539/#ascii-case-insensitive
[fixture]: https://github.com/html5lib/html5lib-tests/blob/c5495c539ca8a79c3c5107f5f14010bcff9a35d5/tokenizer/test4.test#L301-L307
