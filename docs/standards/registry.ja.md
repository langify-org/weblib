# 規格の変更でどの保証を見直すか

[規格の地図](README.ja.md) · [English](registry.md) · [レビュー用テンプレート](../../.github/PULL_REQUEST_TEMPLATE/standard.md)

`<div id=a ID=b></div>` には、名前が重複する属性がある。字句解析器がエラー後も処理を続けると、先の値だけが残る。できあがった木からは、最初から属性が一つだった場合と区別できない。そこで[著者が守る条件と字句解析器の処理](claims/html.json)を別々に登録した。[両者の一致の定理](../html/README.ja.md)は、属性名の綴りを前提にこの二つを結びつける。

一方、[UTF-8 の項目](claims/utf8.json)には [Utf8.validate_iff](../../Utf8.lean) がある。任意のバイト列に対して検査関数と [Utf8.Valid](../../Utf8/Grammar.lean) の一致を述べる定理で、HTML の符号化判定は範囲外だ。これらの項目は管理方法を試す例で、規格全体に対する進捗率は示さない。

## 手元で確認する

リポジトリのルートで実行する。最初の 3 コマンドは Python 3.10 以上だけで動く。

~~~sh
python3 tools/standards.py check
python3 tools/standards.py impact infra
python3 tools/standards.py impact 'html#attributes-2'
bash tests/check.sh proofs
python3 tools/standards.py report > /tmp/weblib-claims.json
~~~

- `check` は記録と依存関係をオフラインで調べる。`impact` に規格 ID、登録した条文、規則 ID のいずれかを渡すと、影響を受ける規則と、その理由になった条文や前提をたどれる。
- 証明検査では Lean の環境で名前を解決し、登録された定理を[推移的な公理検査](../../tests/Proofs.lean)に加える。定義を定理として登録すると失敗する。定理が条文を正しく表すか、実装がその関数を使っているかは人が確認する。
- `report` は証明検査を実行してから、Git コミット、未コミット変更の有無、Lean 版、採用版、規則、監査結果を JSON で出力する。公開時は変更の残っていない作業ツリーを使い、出力先はツリーの外にする。原典の取得や外部事例の実行は行わない。

## 原典を照合する

~~~sh
python3 tools/standards.py verify
python3 tools/standards.py diff html
python3 tools/standards.py diff infra
# 別の版を指定する場合は、保存した単一ページの HTML を渡す。
python3 tools/standards.py diff html --candidate /path/to/candidate.html
~~~

これらのコマンドはネットワークを使い、採用版を変更しない。`verify` は固定したファイルを取得し、HTTP の圧縮を展開した後の SHA-256、参照するアンカー、字句解析と木構築の事例を確認する。生成した HTML 文字参照表、DOCTYPE 識別子表、SVG の補正表も照合する。ハッシュが異なる場合は更新前に原因を調べる。

`diff` は採用版を検査し、WHATWG の現行ページが示すスナップショットと比較する。手元の候補版を渡すと比較先だけを置き換える。出力には候補版とそのハッシュ、消えたアンカー、変化した区間、見直す規則が含まれる。アンカー自身または直前の見出しから、次の見出しの直前までの HTML を比べる。見出しの階層は問わない。同じ表にある別のエラーの変更でも候補になる。区間外の変更は見落としうるため、外部定義も個別に調べ、上流の変更内容を読んで判断する。

## 規則を追加・更新する

1. [原典](sources)を登録する。拡張子を除くファイル名が規格 ID になる。スナップショット URL にコミットを含め、RFC では適用した正誤表を別に記録する。HTML と Infra の版は個別に決める。
2. [規則](claims)を一件コピーする。節番号が変わっても維持できる ID を選び、対象者、主張、範囲、解釈の差が出る例、`規格ID#アンカー` を書く。`requires` は意味上の前提となる規則 ID に限る。引用関係は[別の地図](references.ja.md)で扱う。
3. 監査から見える Lean 宣言の完全修飾名を書く。証拠がない欄は空配列にする。テスト参照にはスイート ID と事例 ID を書く。[字句解析](../../tests/html/upstream.json)はファイル内で一意な説明文、[木構築](../../tests/wpt-html/upstream.json)は `tables01.dat#1` のようにファイル名と 1 始まりの番号を使う。版の更新時は番号の指す入力も確認する。[字句解析](../../Interop/Html/compare.py)と[木構築](../../Interop/Html/tree.py)は別々の比較器で実行する。
4. 定期的に、また採用版を変更する前に、上流との差分を確認する。PR に影響範囲、入力例、保留理由、移行方法を残す。その版を使う公開項目の確認が済むまで旧版を維持し、採用時に版・規則・証明・例をまとめて変更する。旧版の解釈ミスであれば上流更新とは分け、影響する公開版を明記し回帰例を加える。
