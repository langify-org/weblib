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

## メッセージとターゲット

[§6](https://www.rfc-editor.org/rfc/rfc9110.html#section-6) の `Message` は版、制御情報、二つのフィールド節、任意の内容ストリームからなる。最後まで観測したメッセージでも、内容がない場合（`none`）と長さ 0 の内容（`some []`）を区別する。204 はヘッダー節で終わる。205 は内容の生成を禁じるが、境界の確定が要る。CONNECT の成功でトンネルが始まる。[メッセージの例](../../examples/HttpMessage.lean)はトレーラー処理、要求と応答の対応付け、版の選択も扱う。

`TargetUri` は [RFC 3986 の参照解決](../../Spec/Uri/Resolution.lean)を使い、フラグメントを取り除く。`Address.Reference` はフラグメントや値のない区切り記号も保持できる。構文解析後に `Address.Valid` で空のホストを、`Address.Producer` で userinfo を除く。`Origin.Of` はポートが省略・空の場合に既定値を使い、10 進表記を桁数の上限なしで解釈する。ローカルの TCP 接続方針では 65536 を拒否できる。権限の判定には実際の接続、DNS の結果、証明書の検証結果を与える。ライブラリ内では通信や証明書検証を行わない。[ターゲットの例](../../examples/HttpTarget.lean)を参照。

[Connection の処理](../../Spec/Http/Connection.lean)では受信時の指定をヘッダーとトレーラーから除去する。`Connection.Strips.no_leak` は新しいフィールドの追加前の両方の節に成り立つ。次の送信者が版を指定し直す。キャッシュ、プロキシ、スキーム別処理の順は代表的な経路選択方針である。[Via と Upgrade の例](../../examples/HttpRouting.lean)ではプロトコル履歴の統合条件、層の順、101 に先行する 100 の条件を区別する。文法の再帰部分では `Grammar.CommentText` を保持するようにした。独自の `Grammar.Rule` で再帰部分を直接使う場合、綴りには `Grammar.commentText`、従来のエスケープ推奨の判定には `Grammar.comment` を使う。

## 表現とメソッドの契約

[表現の例](../../examples/HttpRepresentation.lean)では符号化の適用順を保ち、数値解釈の前の先頭ゼロも残す。`ContentLength.read_iff` は厳密な送信用の解釈、任意の修復、上限付きの空要素の許容を区別する。`ContentLength.Agreement.no_conflict` はどの二つの数値が違っても共通の解釈が存在しないことを示す。`Coding.Applies.inverse` は符号化されたデータに対する変換が可逆であると仮定する。圧縮処理、選択した表現、各フィールドの定義は呼び出し側が与える。

[メソッドの作用](../../Spec/Http/Method.lean)は、要求されたリソース状態の変化を扱う。`Method.Stable.repeat` は安定な作用を 1 回以上適用した結果が 1 回の結果に等しいことを示す。ログ、並行する更新、応答コードには違いがあり得る。[メソッドの例](../../examples/HttpMethods.lean)はプロキシの再試行制限、明示的な鮮度、同じ対象への POST 応答の再利用を区別する。完全なキャッシュ方針を適用するには RFC 9111 も必要になる。

## 文脈と応答処理

- [日付](../../Spec/Http/Date.lean)は受信用に 3 形式、送信用に 1 形式を扱う。UTC の現在時刻とうるう秒を許す日は外から与える。年が 2 桁の場合、受信側は 50 年の境界で時刻まで比較する。
- [RFC 5322](https://www.rfc-editor.org/rfc/rfc5322.html) から日付の制約とメールボックスの文法を参照する。`From.mailbox false` は現行の構文を、`From.valid` は HTTP のフィールド制約を満たす旧式の構文も受け付ける。言語タグの文法は [RFC 5646 §2.1](https://www.rfc-editor.org/rfc/rfc5646.html#section-2.1) に従う。参照した節を追跡するために両文書の版を独立に登録した。メールの配送、言語登録簿での有効性、両文書全体の網羅は対象外である。
- [文脈の例](../../examples/HttpContext.lean)はリダイレクトでフラグメントの省略と明示的な空を区別する。`Expect.Head.Origin.no_wait` は、要求ヘッドにより即時判定が必要になった場合の本文待ちを除外する。`Quality.Wire.Represents` は交差乗算で小数を 0〜1000 の整数に対応付ける。`TE.parse` は末尾の q を転送パラメータとも重みとも読める。`TE.read` は q と trailers を制御用に予約する。
- [ステータスの例](../../examples/HttpStatus.lean)は 3 桁の構文、有効な HTTP ステータス、未知の番号の扱い、5xx としての回復を分ける。`Status.Finishes.only_final` は二つ目の最終コードを除外する。`Redirect.Method.preserve` は 307 と 308 のメソッドを維持する。`Redirect.Plan.rebuild` の結果に新しい対象向けの自動生成ヘッダーを補ってから送信する。`Status.Failure.Explains` は応答の理由を観測事実と照合する。許されるステータスはサーバーの選択肢の一つである。解析済みのチャレンジ、能力、アプリケーションの判断は外から与える。
