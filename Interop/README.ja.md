# 外部照合の実行と読み方

[Weblib](../README.ja.md) · [English](README.md) · [外部照合の規約](../policy/interop.ja.md) · [何を証明するか](../docs/principles.ja.md)

外部照合は Weblib の実行結果を別の実装や公開された事例と比較します。リポジトリのルートで次を実行すると、[比較事例の件数](../docs/progress/comparisons.md)を再現できます。Linux の Nix 環境で比較相手とテスト集の版を固定しています。

```sh
nix run .#coverage > coverage.md
```

通常の `nix develop` は比較用ランタイムを追加しません。全スイートは `nix develop .#interop -c lake test -- interop`、個別のスイートは `nix develop .#uri -c lake test -- Uri` のように実行します。シェル名はディレクトリ名を小文字にしたものです。全件実行では [Nix](default.nix) が `WEBLIB_PEERS` にランナーのディレクトリを設定し、各 `check.sh` に専用の `PATH` と比較データを渡します。

`coverage.md` に比較ごとの結果と実行・未実行・失敗の集計が入ります。[カバレッジ集計規約](../policy/coverage.ja.md)では、生成入力が満たした条件も別途数えます。ビルドログと未対応の内訳は標準エラーに出ます。

| 名前 | 比較するもの | 外部の依存先 |
| --- | --- | --- |
| [Abnf](Abnf/compare.mjs) | 文法そのものの受理と、生成した文法での入力の合否 | [Python abnf 2.5.1](https://pypi.org/project/abnf/2.5.1/) |
| [Http](Http/compare.mjs) | [フィールド、転送、日時、Content-Type と multipart](#http) | Node.js、Go、CPython、h11、Python abnf、Guava |
| [Greeting](Greeting/batch.mjs) | 応答 ID、挨拶、引数エラー、通知への無応答 | Node.js |
| [JsonPointer](JsonPointer/keys.mjs) | ABNF から導出した復号器と独立に求めたキー列。空の経路と拒否も区別する | Node.js と任意の [C++](JsonPointer/keys.cpp) |
| [JsonRpc](JsonRpc/store.mjs) | [逐次実行の例](../examples/JsonRpc/Store.lean)と状態遷移モデル。通知による更新も観測する | Node.js |
| [JsonSchema](JsonSchema/suite.mjs) | 同じ公式事例を文書評価と CLI に渡す。形式ごとの検査は別に集計する | Node.js の正規表現、[固定したテスト集](JsonSchema/upstream.json) |
| [JsonText](JsonText/Suite.lean) | バイト列の受理・拒否。期待値の指定がない事例は集計を分ける | [JSONTestSuite](https://github.com/nst/JSONTestSuite) |
| [Uri](Uri/compare.mjs) | 構文、成分の境界、解決、比較、利用側の判断 | [uriparser 1.0.3](https://uriparser.github.io/)、Python abnf 2.5.1、Python 標準ライブラリ |
| [Sse](Sse/compare.mjs) | 送信用の文法、復号、チャンクごとの通知と確定した ID、最終状態 | [eventsource-parser 4.1.3](https://www.npmjs.com/package/eventsource-parser/v/4.1.3), Node.js, Python abnf 2.5.1 |

## 差分 PBT の対象と再現方法

[入力生成](WeblibInterop.lean)は Lean で行い、縮小は対象ごとに行います。Node.js が入力を実行ファイルへ渡し、結果を比較します。

- [Abnf](Abnf/Generate.lean) は 640 件の規則列を改行補正せずに Lean の両版へ渡します。[Python 側](Abnf/peer.py)は RFC 5234 の構文を `rfc5234.Rule`、改訂版を `ABNFGrammarRule` で判定します。`%i` と `%s` は改訂版だけが受理します。受理した閉じた文法では、両版で共通の Python の処理系を使って語の合否を調べます。prose-val、再帰、不正な規則、`=` 前後のコメントは構文だけを比較します。コメントの一部を Python 側が拡張定義と誤認するためです。
- [JsonPointer](JsonPointer/Generate.lean) は 128 個の文字列を生成します。復号したキー列、ルートを表す空の列、構文エラーを区別します。Nix では [nlohmann/json](JsonPointer/keys.cpp) にも同じ入力を渡します。文書内に参照先が存在するかは調べません。
- [JsonRpc](JsonRpc/Generate.lean) は 1〜24 要素のバッチを 48 個生成します。状態の変化は後続の `get` の応答で観測します。入力順の応答を期待するのは、この逐次サーバーの選択です。[規格](../Spec/JsonRpc/Batch/Defs.lean)は順序の変更を許しています。
- [Sse](Sse/Generate.lean) は 1,024 件のバイト列と分割位置を生成します。[Python](Sse/wire.py) で厳密な UTF-8 と送信側の文法を照合します。Node.js の `TextDecoder` と `MIMEType`、eventsource-parser のコールバックで、BOM、改行、チャンクごとの通知順と確定した ID を調べます。`retry` はコールバックの数値と元の十進表記から得た `BigInt` を照合します。オリジンと実行時の閉鎖状態は入力として与え、ブラウザは使いません。
- [Uri](Uri/Generate.lean) は 1,440 件を生成します。[Node.js](Uri/compare.mjs) が C++ と Python をそれぞれ起動し、正規化は C++ と直接比較します。成分を使うモデルには対象の入力と一緒にその成分を渡します。[uriparser](Uri/peer.cpp) で成分の境界、解決、ポート表記を保つ正規化を照合します。[Python](Uri/peer.py) では abnf の文法と標準の符号変換・アドレス・URL 処理を使います。台帳・既定値・別名の根拠・メディア型・アクセス制約は独立したモデルで比較します。IDNA は国際化ラベル 1 種を使い、DNS 問い合わせや通信は行いません。

各対象の既定シードは `20261221` です。不一致を単独で再現できるときは、文字や要求を削っても差が残る入力を表示します。同じコミットで表示されたシードを指定してください。

```sh
nix develop .#abnf -c env WEBLIB_SEED=42 lake test -- Abnf
nix develop .#http -c env WEBLIB_SEED=42 lake test -- Http
nix develop .#jsonpointer -c env WEBLIB_SEED=42 lake test -- JsonPointer
nix develop .#jsonrpc -c env WEBLIB_SEED=42 lake test -- JsonRpc
nix develop .#uri -c env WEBLIB_SEED=42 lake test -- Uri
nix develop .#sse -c env WEBLIB_SEED=42 lake test -- Sse
```

### ABNF の比較相手との相違

`x = <a date>` に CRLF を続けると、Python abnf 2.5.1 の `rfc5234.Rule` は規則列を拒否します。[RFC 5234 §4](https://www.rfc-editor.org/rfc/rfc5234.html#section-4) が認める `prose-val` が `element` の選択肢から抜けています。そこで接頭辞を含まない prose-val の例は両版とも `ABNFGrammarRule` の共通規則と比較し、[固定例](../examples/Abnf.lean)でも Lean の両版を検査します。Python 側の二つの入口は同じライブラリに属します。

### URI の比較範囲

基底 `x:/a` に対する `/.//g` では、uriparser は authority がなく `//` で始まるパスを文字列に戻すために `/.` を補います。[照合コード](Uri/peer.py)はその表記を確認してから成分を比較します。C 側では `x:a/../b` のパスの先頭の `/` が消え、基底 `x` に対する `X:g` では大小文字を区別します。この 2 種類の処理は [Python モデル](../docs/progress/comparisons.md#obs-Uri.rootless)で比較します。

### SSE の比較範囲

`lake exe progress verify` は[原文の文法](Sse/stream.abnf)と HTML の固定版を照合します。[検査コード](Sse/SseSuite.lean)は改行を CRLF に戻し、ABNF の両版で同一の文法が一つだけ得られることを確認し、すべての生成入力で `validWire` と受理判定を比べます。ここでは Weblib の ABNF 処理を共有します。独立した送信側の検査には [Python](Sse/wire.py) を使います。

[JavaScript モデル](Sse/compare.mjs)は最終 URL のオリジンと実行時の閉鎖状態を与え、`retry` のコールバック値を行から `BigInt` で求めた正確な値と対応付けます。コールバックの数値だけでは `9007199254740993` と丸めた値を区別できません。[固定の回帰テスト](../examples/Sse.lean)は Lean の例として実行し、生成件数には加えません。

### HTTP

[Lean](Http/Generate.lean) で全入力を生成してから各実装を起動します。JSONL 中の符号位置 0〜255 はそれぞれ 1 オクテットを表します。[Node](Http/compare.mjs) が [Lean の実行結果](Http/HttpSuite.lean)、外部実装、[固定した相違例](Http/regressions.mjs)を検査します。[観測項目](Http/observe.mjs)の集計対象は生成入力のみです。検査済みの行には、期待した相違を確認した行も含みます。固定の回帰例や既知の差を確認した比較は一致として計上しません。

- [Node.js 24.22.3](Http/node.mjs) はメモリ上の応答を llhttp 9.4.4 で読みます。[ヘッダーの三つの表現](https://nodejs.org/api/http.html#messageheadersdistinct)で順序、表記、各値、生成した拡張名のコンマと空白による結合、Set-Cookie の分離を比べます。名前と値の検査関数では文字集合を確認します。`util.MIMEType` では型とサブタイプ、パラメータ、直列化を比べます。引用したトークン、英字のエスケープ、区切り文字があるため引用が必要な場合を扱います。[WHATWG の直列化](https://mimesniff.spec.whatwg.org/#serialize-a-mime-type)は値の大小文字を保つので、HTML の短縮表記の比較では `utf-8` を小文字で与えます。
- [Go 1.27.4](Http/peer.go) は `net/textproto` と `Header.Values` で名前ごとの値を比べ、実際の [ReverseProxy](https://pkg.go.dev/net/http/httputil#ReverseProxy) が転送先に渡すリクエストを取得します。Connection に指定されたフィールドの削除と、それ以外の生成対象の保持を確認します。[MIME パーサー](https://pkg.go.dev/mime#ParseMediaType)が返すのはマップなので、名前が一意の場合に限り一致を評価します。`http.ParseTime` と `Time.Format` では共通の範囲で UTC と IMF 表記を比べます。[Multipart](https://pkg.go.dev/mime/multipart) では境界値の受理（先頭・内部・末尾の全オクテット、長さ 0〜71）、同名のパートヘッダーを 0〜3 件含み空のエピローグを付けた生成結果、各パートの内容を比べます。
- [Python](Http/peer.py) は [abnf 2.5.1](https://pypi.org/project/abnf/2.5.1/) の RFC 9110 文法と構文木で送信側の Connection リスト、コメント、パラメータの各出現、HTTP 日時などを比べます。[h11 0.16.0](https://github.com/python-hyper/h11/blob/v0.16.0/h11/_headers.py) は元の行と、空要素を含むリストから得た Connection のトークンを返します。CPython 3.14.10 の `urllib.request.parse_http_list` で引用文字列のリスト、[email](https://docs.python.org/3/library/email.message.html) で charset、境界、各パートの内容、継続行を展開した拡張フィールド、digest と通常の既定値の違いを確認します。
- [Guava 33.4.8-jre](Http/Guava.java) は元の ASCII 表記を二つ解析し、[MediaType.equals](https://github.com/google/guava/blob/v33.4.8/guava/src/com/google/common/net/MediaType.java) で比較します。`Media.equivalent .standard` と照合するのは、順序、引用とエスケープ、型、サブタイプ、名前、charset の大小文字、multipart の境界など厳密に比較する値、パラメータの有無と重複回数を変えたときの判定です。重複回数を変える検査で確認できるのは比較関係までです。重複時の回復や登録上の妥当性は検証しません。HTTP の比較にだけ固定した JAR 一つとヘッドレス JDK を使います。Lean ライブラリの利用には Java のビルド環境も実行系も不要です。
- [Nix で固定](Http/peer.nix)した[実行系とライセンス](../THIRD_PARTY_NOTICES.md)を使います。この組み合わせならサーバーを配備せずに、フィールド・プロキシ・メディアタイプ・MIME を独立に観測できます。[httparse](https://docs.rs/httparse/latest/httparse/) や [curl のヘッダー API](https://curl.se/libcurl/c/curl_easy_header.html) は主に行の抽出で既存の観測と重なり、[Werkzeug](https://werkzeug.palletsprojects.com/en/stable/http/#werkzeug.http.parse_options_header) は不正なオプションを読み飛ばします。一般の登録内容の意味、回復策の裁量、切り詰めの安全性、MIME 全体の妥当性、任意の受信上限、アプリケーションの判断は計上しません。

#### 小さな入力での相違

[インベントリ](../standards/inventory/rfc9110.json)から各実装・条文に対応する `Http.Witness` の定理をたどれます。定理は Weblib の読みを、比較コードは上記の版の実装の挙動を検査します。MIME、Fetch、不正入力からの回復を目的とする API は別の契約に従うことがあります。

| 入力 | Weblib の読みと外部実装の観測結果 |
| --- | --- |
| `a/b;x=1;X=2` と `a/b;x=1;x=1` | どちらも 2 件を保持し（[§8.3.1](https://www.rfc-editor.org/rfc/rfc9110.html#section-8.3.1)）、名前の重複を判定します（[RFC 6838 §4.3](https://www.rfc-editor.org/rfc/rfc6838.html#section-4.3)）。Node は最初を採用し、Go は衝突を拒否して同じ値を一つにまとめます。 |
| `a/b;x="\a"` と `a/b;;` | HTTP では `a` と読み、二つの空の位置も許します（[§§5.6.4–6](https://www.rfc-editor.org/rfc/rfc9110.html#section-5.6.4)）。Node は一致し、Go は `\a` を保持して後者を拒否します。 |
| `a/b;x*=a` と `a/b;x*=utf-8''a` | [§5.6.2 のトークン](https://www.rfc-editor.org/rfc/rfc9110.html#section-5.6.2)には `*` を含められます。HTTP と Node は名前 `x*` と値をそのまま保持します。Go は [RFC 2231](https://www.rfc-editor.org/rfc/rfc2231.html) の処理で前者を落とし、後者を `x=a` とします。 |
| `a/b;x =y` と `a/b;x= y` | 両方とも [§5.6.6](https://www.rfc-editor.org/rfc/rfc9110.html#section-5.6.6) に反します。Go は両方を `x=y` とします。Guava はどちらも `a/b;x=y` と等しいと判断します。Node は前者のパラメータを落とし、後者の値の先頭の空白を残します。 |
| `a/b;x="\\";charset=z` | 閉じ引用符の前にバックスラッシュ 1 個を表す引用ペアがあります。CPython の `Message.get_content_charset()` は `z` を見落とし（[§8.3.2](https://www.rfc-editor.org/rfc/rfc9110.html#section-8.3.2)）、`EmailMessage`、Go、Node は保持します。シード `20261221` の入力を縮小して発見しました。該当する生成入力もすべて新しいヘッダー API で比較し、旧 API の一致には計上しません。 |
| Content-Type の 2 行 `a/b` と `a/c`、または `a/b;x="` と `"` | 両方とも重複です（[§8.3](https://www.rfc-editor.org/rfc/rfc9110.html#section-8.3)）。Node の `headers` は最初を採用します。`Response.blob().type`（Undici 7.30.2、[Fetch](https://fetch.spec.whatwg.org/#concept-header-extract-mime-type)）では `a/c` と `a/b;x=", "` になります。[メディアタイプの反例](../Spec/Http/MediaWitnesses.lean)を参照してください。 |
| `Tuesday, 01-Jan-69 00:00:00 GMT` | [§5.6.7](https://www.rfc-editor.org/rfc/rfc9110.html#section-5.6.7) に 2026-01-01 UTC と `upcoming` を与えると 2069 年です。Go の固定した閾値では 1969 年になります。 |
| `Sun Jan  1 00:00:00 2000` と `Sat, 31 Dec 2016 23:59:60 GMT` | 両方とも文法を満たします。Go は誤った曜日を受理し、うるう秒を拒否します。[日時の反例](../Spec/Http/DateWitnesses.lean)は[曜日の一致](https://www.rfc-editor.org/rfc/rfc5322.html#section-3.3)を課し、当日に正のうるう秒を与えます。 |
| 境界 `a` に対して `--a\n\n\n--a--` | Go と CPython は空のパート 1 件に回復します。[§8.3.3](https://www.rfc-editor.org/rfc/rfc9110.html#section-8.3.3) は送信者に CRLF を要求し、[厳格な二つの読み](../Spec/Http/Encapsulation.lean)はいずれも LF だけの改行を拒否します。 |

不一致時には、同じ比較が失敗する範囲で行、パート、オクテットを削ります。縮小した JSON 1 行を `case.jsonl` に保存し、`WEBLIB_HTTP_REPLAY=$PWD/case.jsonl nix develop .#http -c lake test -- Http` で再現できます。再生時は集計用の観測を出力しません。

## 公開テスト集で数えているもの

[JSONTestSuite](https://github.com/nst/JSONTestSuite) には受理・拒否が指定された 283 件と、どちらも認める 35 件があります。後者は結果だけを記録します。

[JSON Schema](JsonSchema/suite.mjs) では同じ 1,392 件を 2 通りに評価します。さらに `format` の判定器を独立に調べます。

| 対象 | 一致 | 未対応 |
| --- | ---: | ---: |
| [文書評価](../docs/jsonschema/document.ja.md) | 1,392 | 0 |
| [`validate`](../docs/jsonschema/implementation.ja.md) | 920 | 472 |
| [`format`](../docs/standards/formats.ja.md) | 234 | 576 |

[形式の照合](JsonSchema/Formats.lean)で `false` は文字列の拒否、`null` は判定器がないことを表します。[`provedFormats`](../Spec/JsonSchema/Formats.lean) に判定器と証明を追加すると、次回からその形式も照合できます。

## Nix を使わずに実行する

共通の依存は Lean 4.37.1 と Bash です。JsonText 以外は Node.js 24、Abnf・Http・Uri・Sse は Python 3、JsonSchema は GNU tar と gzip も使います。表の名前を指定すると一つの対象だけを実行できます。

```sh
lake test -- interop > coverage.md
lake test -- Greeting
WEBLIB_SEED=42 lake test -- JsonPointer
```

- `WEBLIB_ABNF_PEER` — Python 3 用の abnf 2.5.1 wheel のパス。未指定なら Abnf・Http・Uri・Sse をスキップ
- `WEBLIB_HTTP_GO` — `go build -trimpath -o /tmp/weblib-http Interop/Http/peer.go` で作った Go 比較用実行ファイルのパス。未指定なら Http をスキップ。Python に h11 0.16.0 も必要
- `WEBLIB_HTTP_GUAVA` — [Http/peer.nix](Http/peer.nix) と同様に Guava 33.4.8-jre と [Guava.java](Http/Guava.java) を使う実行ファイルのパス。未指定なら Http をスキップ
- `WEBLIB_SSE_PEER` — `dist/index.js` を含む eventsource-parser 4.1.3 の展開先。未指定なら Sse をスキップ
- `WEBLIB_URI_PEER` — [Uri/peer.nix](Uri/peer.nix) と同様に uriparser 1.0.3 と nlohmann/json でビルドした [C++ 比較用プログラム](Uri/peer.cpp)のパス。未指定なら Uri をスキップ
- `WEBLIB_JSON_SUITE` — JSONTestSuite の `test_parsing` ディレクトリ。未指定なら JsonText をスキップ
- `WEBLIB_SCHEMA_SUITE` — 固定版のアーカイブ。未指定なら初回に curl で取得してハッシュを確認
- `WEBLIB_POINTER_PEER` — C++ で書いた比較用実行ファイルのパス。未指定なら JavaScript だけで比較

[外部テスト集のライセンス](../THIRD_PARTY_NOTICES.md#external-test-data)

## JSONTestSuite の手動実行

[JSONTestSuite の固定版](https://github.com/nst/JSONTestSuite/tree/1ef36fa01286573e846ac449e8683f8833c5b26a/test_parsing)を使う任意の検査。Linux で深い入れ子の事例に対応するため、検査プロセスのスタック上限を 256 MiB とした。

```sh
suite=$(mktemp -d)
rev=1ef36fa01286573e846ac449e8683f8833c5b26a
git -C "$suite" init -q
git -C "$suite" fetch --depth=1 https://github.com/nst/JSONTestSuite.git "$rev"
git -C "$suite" checkout -q FETCH_HEAD -- LICENSE test_parsing
WEBLIB_JSON_SUITE="$suite/test_parsing" lake test -- JsonText
```

[検査コード](JsonText/Suite.lean)はバイト列を直接渡す。`y_` 95 件と `n_` 188 件がすべて一致。期待結果の指定がない `i_` 35 件は 21 件を受理し、14 件を拒否した。`WEBLIB_JSON_SUITE` が未指定なら `lake test` は実行ファイルのビルドまで行い、この照合を未実行と記録する。存在しないパスを指定すると検査は失敗する。

## JSON Schema の照合条件

```sh
lake test -- JsonSchema
```

[公式テスト集の固定版](https://github.com/json-schema-org/JSON-Schema-Test-Suite/tree/b529d5fbf5e200f4723c3a7f895ca1e8aeb07572/validation)から、2020-12 に該当する直下の事例と一部の数値事例を選ぶ。タグは無指定と `format-annotation` が対象。[検査コード](JsonSchema/suite.mjs)は十進数の精度を保ってネイティブ実行に渡し、期待値と比較する。

正規表現の字句検査は省き、検索に [Node.js の RegExp](JsonSchema/regex.mjs) を使う。別に[六形式の検査](JsonSchema/suite.mjs)で 234 件が一致した。

この[照合用のプログラム](JsonSchema/Document.lean)は深さを 128 に固定し、外部リソースをテストデータから受け取る。`judgment_iff` は判定が存在すれば十分な深さがあることを示す。すべての入力に 128 で足りるとは限らない。

### テスト集を更新するとき

[CLI の既知の未対応箇所](JsonSchema/unsupported.json)は固定版のファイル名と、絞り込み前の `/tests` 配列の添字で表す。全件を実行し、これまで判定できた箇所が未対応に変われば、その位置を報告する。新たに判定できた箇所は公式の期待値と照合したうえで成功とし、以後も保護するにはその添字を一覧から外す。テスト集の版を変えるときは添字も見直す。

## 照合を増やす

終了コード規約（`0`・`77`・その他の非ゼロ）、現役の比較 API 選定、偏りのないドメイン生成器、純粋一致の差分 PBT、最小 1 行再現例による相違分離（`divergences`）、`WEBLIB_SEED` によるシード固定、最小反例の縮小、[`policy/peers.json`](../policy/peers.json) への比較相手登録、`observations` での比較元区分（`implementation` と `Interop` 非計上の `model`）については[外部照合・差分 PBT 規約](../policy/interop.ja.md)に従ってください。

`check.sh` の隣に [Greeting の例](Greeting/peer.nix)と同様に `peer.nix` を追加します。実行系を `packages` に、必要な固定データを `env` に指定します。Abnf・Http・Uri・Sse は [abnf 2.5.1 の固定版](peers/abnf-2.5.1.nix)を共有し、それぞれが Python を指定しています。

[ランナー](../tools/WeblibTest.lean)は直下の `<対象>/check.sh` を探し、リポジトリのルートから Bash で実行します。[最小の例](Greeting/check.sh)は実行ファイルをビルドして比較を呼ぶ 2 行のスクリプトです。成功時に限り、標準出力へ `| 対象 | 結果 | 範囲 |` の形で行を出力できます。
