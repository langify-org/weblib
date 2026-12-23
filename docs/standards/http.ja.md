# HTTP のフィールドと Content-Type

[Weblib](../../README.ja.md) · [English](http.md) · [節ごとの進捗](../progress/rfc9110.md#scopes) · [外部実装との比較](../../Interop/README.ja.md#http)

次の 2 行を受信したとする。

```http
Content-Type: a/b;x="
Content-Type: "
```

どちらの値も単独ではメディアタイプとして読めない。ところが、コンマと空白で結合すると `a/b;x=", "` と読める。挿入した区切りがパラメータの値になっている。[`Witness.spliced_type`](../../Spec/Http/MediaWitnesses.lean) は許される空白の**すべての選び方**でこれが起きることを示す。結合済みの文字列だけを受け取る側には、重複を見抜く手段がない。[RFC 9110 §§5.2–5.3](https://www.rfc-editor.org/rfc/rfc9110.html#section-5.2) と [§8.3](https://www.rfc-editor.org/rfc/rfc9110.html#section-8.3) に従って結合の可否を判断するには、フィールドの定義が要る。

一方、先頭行が正しいメディアタイプなら、コンマはすべて完結した引用文字列の中にある。次に挿入した区切りはデータにならない。[`ContentType.combined_iff`](../../Spec/Http/ContentType.lean) は、先頭行がこの引用条件を満たせば、どの結合から読み取れる型の集合も、元の行を調べて単一の宣言として読み取れる型の集合に等しいことを示す。したがって重複があれば、後続行が何であっても失敗する。[Representation](../../examples/Http/Representation.lean) ではこの定理をパーサーに適用した。失敗だけからは、重複と 1 行の構文エラーは区別できない。

## まず行を残す

[`Field`](../../Spec/Http/Fields.lean) は二つのオクテット列の組、`Section` は行の列、`Fields` はヘッダー部とトレーラー部の組。各 HTTP バージョンの復号器から、行の順序と表記、`0xff` を含むバイト列をそのまま受け取る。例で使う `bytes` は Lean の文字列を UTF-8 に符号化する。復号器が先に行を結合したり、不正な UTF-8 を置換したりすると、元の情報が失われる。

`Selects n s xs` は名前 `n` の各出現と値の列 `xs` を対応付ける。名前は ASCII の大小文字を同一視し、出現順を保つ。`[]` は欠落、`[[]]` は空値が 1 件。結果は一意で、行の列を連結してから抽出しても、抽出結果を連結しても一致する。**すべての名前**で抽出結果が一致するための必要十分条件は、名前の大小文字の変更と、異なる名前の隣接行の交換で一方から他方を作れること（[`sameFields_iff`](../../Spec/Http/Order.lean)）。別の HTTP バージョンに渡すための名前の小文字化も含む。表記や異なる名前の行同士の位置が必要なら元の列を参照できる。

```lean
import Http

open Http

example (h : Reorders s t) :
    ContentType.Observes s result ↔ ContentType.Observes t result :=
  ContentType.Observes.invariant h.sameFields
```

[Proxy](../../examples/Http/Proxy.lean) は、受信者が新しいフィールド定義を追加したとき、プロキシを経由してもその値を解釈できる条件を示す。その名前を通す設定で、実際の Connection オプションにその名前がないことが必要だ。[`Proxy.Forwards`](../../Spec/Http/Proxy.lean) は両セクションの変換に加え、入力の抽出と出力の妥当性を課す。名前ごとの設定は利用側が与える。[`Extracts`](../../Spec/Http/Recovery.lean) は外側の空白と、CR・LF・NUL がある場合の拒否や置換を扱う。後段に渡さずローカルで処理する場合には別の契約がある。

同じ例で、新しい `Preview: summary` を送った場合を考える。要約の返信を許すなら、古いサーバーは今までどおり全文を返せる。要約を必須にすると互換性を失う。[`SafeExtension`](../../Spec/Http/Dictionary.lean) は、そのフィールドの有無によって許される動作がどう変わるかを表す。未知の行を取り除いても対象メッセージの条件が保たれるなら、`Dictionary.safe_extension` で名前ごとの互換性の証明から、未知のフィールドすべてを無視してもよいことを導ける。

[`Limits.Releases`](../../Spec/Http/Limits.lean) はヘッダー部の終端を確認してからリクエストを適用する。行、名前ごとの集計、セクション全体に独立した測り方と上限を設定できる。超過時にサーバーが返す 4xx は選択できる。[既定の測り方](../../Spec/Http/Accounting.lean)なら [`limits.meter.feed`](../../Decide/HttpDecide/Limits.lean) で受信中の行をまとめて渡し、値を保持せずカウンターを更新できる。拒否は後に何を足しても上限内に戻らないことを意味する。通ったのはサイズ検査だけなので、終端で `release` を使う。独自の測り方では行の追加でサイズが下がる場合もある（[Endpoint の例](../../examples/Http/Endpoint.lean)）。クライアントで値を切り詰めたり捨てたりする場合は、**変更後**もメッセージ境界の解釈とアプリケーションの観測結果が変わらないことを示す。保護対象の名前だけを見る場合の十分条件が `Reduce.safe_of_reads` である。

## 仲介者が結合できる条件

1. フィールドの定義を与える。[`ListRegistry`](../../Spec/Http/Combination.lean) は選択肢ごとに結果の型を持つ。`Fields.Repetition` は両セクションを通して送信時の重複を制約する。応答の Set-Cookie を複数行許す扱いは別に選べる。これを選んでも結合は許さない。[`Witness.cookie_collision`](../../Spec/Http/FieldExamples.lean) は [Cookie の Path に許されるコンマ](https://www.rfc-editor.org/errata/eid3444)を使った反例。
2. 選んだ文法で各行を要素列として読み、全体の要素数を検査する。[`ListRule.Sends`](../../Spec/Http/Lists.lean) と `Receives` は要素数と受信側が許す空要素数を区別する。空リストには固有の表記がある。何件の空要素を許せば合理的かは受信者が決める。送信側の読みは、どの許容数でもそのまま受理される。
3. 要素の文法について [`Delimited`](../../Spec/Http/ListInterpretation.lean) を一度証明する。区切り直前までに値と終端が一意に決まることが要点だ。フィールド値自体の読みが一意で、[データのコンマが引用内にある](../../Spec/Http/Commas.lean)ときは `Delimited.of_quoted` を使える。トークン、引用文字列、構文上正しい Content-Type 値はいずれも満たす。複数行の送信許可は別の条件だ。任意のフィールド値を許すと `a,b` が 1 要素にも 2 要素にも読める。[`Coalesces.preserves`](../../Spec/Http/Coalesce.lean) は次の受信者が許容数を変えても、選んだ解釈が結合前後で同値であることを示す。複数の選択肢が競合する場合、どれを選べるかはフィールドごとに示す必要がある。

[Labels](../../examples/Http/Labels.lean) は要素数 1〜3 のフィールドを定義して `coalesce` を使う。入力サイズを制限した上で `Scanner.inspect` を使えば、構文エラーと各要素の有無を区別し、要素数と許容数のどちらが問題かを診断できる。[`Groups.read_iff`](../../Spec/Http/Grouping.lean) はコンマと空白についてより強い仮定の下で、不正入力を含め繰り返し結合した結果を扱う。コンマの後は空白 1 個が推奨され、他の OWS も許される（[却下された正誤表 9162](https://www.rfc-editor.org/errata/eid9162)）。

フィールド全体の解釈に複数の文法が関わる場合は、[`joinInvariant_iff`](../../Spec/Http/Grouping.lean) を使う。順序を保つどんなグループ化でも結合値の読みの集合が保たれるための必要十分条件は、元の行をつなぐ OWS をどう選んでも読みの集合が変わらないこと。`ListMerge.invariant` は個別の行を読める場合にこの条件を導き、冒頭の例では `Witness.padding_matters` が条件の破れを示す。送信してよいか、抽出後の値として妥当かは別途検査する。

## 表記から処理まで

```lean
import HttpDecide

open Http

def line (v : String) : Field := ⟨ContentType.name, bytes v⟩

#guard ContentType.observe [] == .absent
#guard ContentType.observe [line ""] == .malformed []
#guard ContentType.observe [line "a/b", line "a/c"] ==
  .repeated (bytes "a/b") (bytes "a/c") []
#guard ContentType.rewrite .standard (bytes "Text/HTML; Charset=\"UTF-8\"") ==
  some (bytes "text/html;charset=utf-8")
```

| 確かめたいこと | 使う契約 |
| --- | --- |
| どう書かれていたか | [`MediaType.Reads`](../../Spec/Http/MediaType.lean) は前後の OWS、セミコロン、引用、quoted-pair を残す。`a/b; ;` には異なる[型付き ABNF 構文木](../../Spec/Http/MediaSyntax.lean)がある。`Parameters.pack` は共有する空白の割り当てだけを揃える。`parseMediaType_eq_derived` は拒否も含め、スキャナーと文法から導出したパーサーを結ぶ。 |
| どんなデータがあるか | `Media.Represents` はエスケープを解釈し、パラメータの順序と重複を残す。[外側の OWS を除く効果](../../Spec/Http/Extraction.lean)も証明している。空のパラメータ位置に続く末尾の空白は `media-type` 単独では許されても `FieldValue` を満たさない。`ContentType.Indicates` は両方を満たす 1 件を要求する。 |
| 何を同一視するか | [`Media.Equivalent`](../../Spec/Http/Equivalence.lean) は小文字化した型・サブタイプと、意味のある正規化済みパラメータの多重集合を比較する。名前が重複しなければ検索結果の一致でも特徴付けられる。`normalize` は順序を保ち冪等で、[`Media.key`](../../Decide/HttpDecide/Media.lean) は比較用に整列する。有効な charset は大小文字を同一視し、multipart の boundary は厳密に比較する。他の値は既定で厳密に比較する。意味の有無や大小文字の扱いは登録内容に合わせて指定する。 |
| 送信してよいか | [`Generated`](../../Spec/Http/Send.lean) は配置、パラメータ名の一意性（[RFC 6838 §4.3](https://www.rfc-editor.org/rfc/rfc6838.html#section-4.3)）、multipart の境界値などの共通条件を検査する。`Recommended` は内容を伴い型が既知の場合の送信推奨（SHOULD）、`Describes` は意図との一致を扱う。`Rewrites` は空の位置や引用の違いを捨てる冪等な短縮表記を選ぶ。 |
| どのデータを処理できるか | [`Presents`](../../Spec/Http/Presentation.lean) は厳格な受信方針。欠落時だけバイナリ扱いか復号後の内容検査を選べる。重複行、不正な値、パラメータ名の重複を暗黙に修復しない。選択された表現のメタデータには内容が付随しない。内容の復号と検査は利用側で与える。`Generated.delivery_iff` は検査に頼らず受け渡せる条件を示す。 |

[Events](../../examples/Http/Events.lean) は Spec だけで、検査済みの同値な宣言と同一の復号結果から同じ SSE イベント列の集合が得られることを示す。[Representation](../../examples/Http/Representation.lean) は参照実装を使い、挿入と受け渡しを結ぶ。別名やパラメータ間の依存など、登録内容がより豊かな意味を持つ場合は `Media` を使って個別に解釈する。[正誤表 7419](https://www.rfc-editor.org/errata/eid7419) は §8.3.2 のネゴシエーションに関する参照を訂正する。この API ではネゴシエーションを扱わない。

[§2.4](https://www.rfc-editor.org/rfc/rfc9110.html#section-2.4) に基づいて重複からの回復を検討するなら、[`ContentType.agree`](../../Decide/HttpDecide/Agreement.lean) で完全な 1 行として使える候補を比較できる。候補があり、すべて意味が一致した場合だけ最初の候補を返す。先頭と末尾が同じでも途中に別の型があれば失敗する。[`candidate_iff`](../../Spec/Http/Agreement.lean) は行の削除だけで厳格な検査に通るすべての可能性を特徴付け、`EventClient.repairs` はそのどれを選んでも配信結果が変わらない十分条件を示す。診断に成功しても元の重複は残る。行をまたいで連結する受信者にはこの保証は及ばない。

## その他の共通規則と限界

- [文法](../../Spec/Http/Grammar.lean)と[文法中の位置](../../Spec/Http/Position.lean)で OWS、RWS、BWS、入れ子のコメント、quoted-pair を区別する。[Endpoint](../../examples/Http/Endpoint.lean) は送信時の禁止・推奨と受信時の処理を試す。コメントや空白を許す文法上の位置は呼び出し側が与える。
- [HTTP-date](../../Spec/Http/Date.lean) は 3 通りの表記に型付き ABNF コーデックを使う。送信者は IMF-fixdate を生成する。構文の後で UTC の暦、曜日、うるう秒を検査する。うるう秒の表、現在時刻、2 桁年の最初の世紀解釈を与えると [`Year`](../../Spec/Http/Timestamp.lean) が 50 年の規則を適用する。最初の解釈とフィールド固有の追加の回復策は明示的に選ぶ。`Date.robust` は回復結果も検査する。年が 4 桁なら [`Robust.relay`](../../Spec/Http/IMF.lean) で送信表記が一意に決まる。同じうるう秒の表を使う受信者は、時計や世紀の解釈が異なってもその日時を読み取れる。
- [Multipart](../../examples/Http/Multipart.lean) は外部で長さが決まったメッセージから始める。終端の後に任意のエピローグを置けるので、終端から長さを逆算できない（[`Reads.no_length`](../../Spec/Http/Encapsulation.lean)）。[`Framed`](../../Spec/Http/Part.lean) で復号前に範囲を切り出す。境界行の改行は CRLF に限る。公開版の [RFC 2046 §5.1.1](https://www.rfc-editor.org/rfc/rfc2046.html#section-5.1.1) の文法に従い、先頭バイトから境界が始まってよい（[保留中の正誤表 6776](https://www.rfc-editor.org/errata/eid6776)）。[パートのヘッダー](../../Spec/Http/PartHeaders.lean)は物理行と継続行を残す。[`writeEntities` と `readEntities`](../../Decide/HttpDecide/Entity.lean) は境界と各フィールドの構造をまとめて検査し、ヘッダーの折り返し、内容の省略と空の違い、バイナリ内容を保存する。個々の構造化 MIME フィールド、サブタイプ固有の規則、再帰的に符号化された各パートの完全な検証は未解決。
- [負荷試験](../../examples/Http/Stress.lean)は `lake env bash tools/run-lean.sh examples/Http/Stress.lean 150000` で実行できる。コメントは深さで走査し、名前検索には木による索引を共有できる。CRLF の分割器は任意のチャンクを受け付ける。セクション、入力列、結果の行が同時にメモリに残りうるので、受信時に入力を制限する。証明が保証するのは形式化した関係についての結果で、時間やメモリの上限は含まない。
