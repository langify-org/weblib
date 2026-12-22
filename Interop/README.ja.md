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
| [Greeting](Greeting/batch.mjs) | 応答 ID、挨拶、引数エラー、通知への無応答 | Node.js |
| [JsonPointer](JsonPointer/keys.mjs) | ABNF から導出した復号器と独立に求めたキー列。空の経路と拒否も区別する | Node.js と任意の [C++](JsonPointer/keys.cpp) |
| [JsonRpc](JsonRpc/store.mjs) | [逐次実行の例](../examples/JsonRpc/Store.lean)と状態遷移モデル。通知による更新も観測する | Node.js |
| [JsonSchema](JsonSchema/suite.mjs) | 同じ公式事例を文書評価と CLI に渡す。形式ごとの検査は別に集計する | Node.js の正規表現、[固定したテスト集](JsonSchema/upstream.json) |
| [JsonText](JsonText/Suite.lean) | バイト列の受理・拒否。期待値の指定がない事例は集計を分ける | [JSONTestSuite](https://github.com/nst/JSONTestSuite) |
| [Uri](Uri/compare.mjs) | 構文、成分の境界、解決、比較、利用側の判断 | [uriparser 1.0.3](https://uriparser.github.io/)、Python abnf 2.5.1、Python 標準ライブラリ |
| [Http](Http/compare.mjs) | フィールド文法、リストとメディアタイプの読み、回復と処理方針 | Python abnf 2.5.1、Node HTTP、Headers、MIMEType と独立した JavaScript モデル |
| [HttpTarget](HttpTarget/compare.mjs) | HTTP(S) 参照、生成元、アドレスと保護の判断 | Python abnf、ipaddress、Node net.isIP、URL と JavaScript |
| [HttpMessage](HttpMessage/compare.mjs) | UTC 日時、バージョン、交換の状態、トレーラー | Python abnf、Node UTC Date と JavaScript |
| [HttpRepresentation](HttpRepresentation/compare.mjs) | 表現の選択、符号化、長さ、位置、言語タグ | Python abnf、Node zlib、BigInt、URL と JavaScript |
| [HttpMethods](HttpMethods/compare.mjs) | メソッドの性質と動作、再試行、Allow、Max-Forwards、トンネル | Python abnf、Node HTTP METHODS と JavaScript |
| [HttpRouting](HttpRouting/compare.mjs) | 経路選択、Connection、Via、Upgrade | Python abnf と JavaScript |
| [HttpContext](HttpContext/compare.mjs) | 要求・応答の文脈、連絡先、URI 開示、転送重み | Python abnf、Node URL と JavaScript |
| [HttpStatus](HttpStatus/compare.mjs) | ステータスクラス、成功、必要なヘッダー、リダイレクト | Python abnf、HTTPStatus、urllib、Node HTTP、Fetch と JavaScript |
| [HttpError](HttpError/compare.mjs) | 失敗原因、診断と再試行 | Python abnf、Node HTTP、Fetch と JavaScript |
| [Sse](Sse/compare.mjs) | 送信用の文法、復号、チャンクごとの通知と確定した ID、最終状態 | [eventsource-parser 4.1.3](https://www.npmjs.com/package/eventsource-parser/v/4.1.3), Node.js, Python abnf 2.5.1 |

## 差分 PBT の対象と再現方法

[入力生成と縮小](WeblibInterop.lean)は Lean で行います。Node.js が入力を実行ファイルへ渡し、結果を比較します。

- [Abnf](Abnf/Generate.lean) は 640 件の規則列を改行補正せずに Lean の両版へ渡します。[Python 側](Abnf/peer.py)は RFC 5234 の構文を `rfc5234.Rule`、改訂版を `ABNFGrammarRule` で判定します。`%i` と `%s` は改訂版だけが受理します。受理した閉じた文法では、両版で共通の Python の処理系を使って語の合否を調べます。prose-val、再帰、不正な規則、`=` 前後のコメントは構文だけを比較します。コメントの一部を Python 側が拡張定義と誤認するためです。
- [JsonPointer](JsonPointer/Generate.lean) は 128 個の文字列を生成します。復号したキー列、ルートを表す空の列、構文エラーを区別します。Nix では [nlohmann/json](JsonPointer/keys.cpp) にも同じ入力を渡します。文書内に参照先が存在するかは調べません。
- [JsonRpc](JsonRpc/Generate.lean) は 1〜24 要素のバッチを 48 個生成します。状態の変化は後続の `get` の応答で観測します。入力順の応答を期待するのは、この逐次サーバーの選択です。[規格](../Spec/JsonRpc/Batch/Defs.lean)は順序の変更を許しています。
- [Http](Http/Generate.lean) は入れ子のコメント、任意のオクテット、引用された区切り文字、順序の変更、セクションの区別、サイズ上限を含む 1,024 件を生成します。[Python](Http/grammar.py) は abnf 同梱の RFC 9110 文法を使います。[JavaScript](Http/model.mjs) は独立にオクテットを走査し、与えられた方針で解釈します。
- [HttpTarget](HttpTarget/Generate.lean) は 768 件を生成します。URL と共通の相対パス、参照識別子のバイト列、独立モデルが求める URI 成分と権限の判断を比較します。信頼とサービスの識別に必要な証拠は入力とし、ネットワーク通信や TLS ハンドシェイクは実行しません。
- [HttpMessage](HttpMessage/Generate.lean) は時計、対応バージョン、先行要求、トレーラー方針を変えた 1,024 件を生成します。暦、IMF 形式への出力、うるう秒を許す日の指定、RFC 850 の 50 年境界の両側、内容なしと長さゼロの違いを照合します。入力のチャンクはフレーミングを除去済みです。
- [HttpRepresentation](HttpRepresentation/Generate.lean) は 1,024 件を生成します。順序によって結果の変わるバイト列を使い、符号化の積み重ねを照合します。生成したオクテット列を Node で圧縮し、zlib 包装の有無と gzip の CRC 不一致も独立に確認します。compress、gzip、deflate の内部処理は外部に委ねます。言語タグは構文を検査し、運用中のレジストリは参照しません。
- [HttpMethods](HttpMethods/Generate.lean) は 1,152 件を生成します。Node のメソッド一覧で標準の 8 種類と未知の名前・大小文字違いを区別します。動作表、数値計算、列の射影から独立に各判断を求めます。キャッシュの可否、情報の機密性、アプリケーションの効果は入力です。TRACE は直列化前のメッセージを反映します。
- [HttpRouting](HttpRouting/Generate.lean) は順序付きメッセージと転送計画を 1,536 件生成する。外部文法で Connection、Via、Upgrade を確認し、独立モデルで除去後の両フィールド節、コメントを含む中継履歴、統合の推奨、切り替えの層順と継続を比較する。
- [HttpContext](HttpContext/Generate.lean) は 1,536 件の要求ヘッド、識別情報、URI 参照、TE メンバーと重みを生成する。文法を abnf、共通の参照解決を Node URL、応答のタイミング、情報開示、製品列、重みの意味を独立モデルと比較する。`//@x` は WHATWG URL が空の userinfo を落としてスラッシュを補うため、RFC 3986 の表記保持は独立モデルのみで確認する。
- [HttpStatus](HttpStatus/Generate.lean) はステータス番号、応答列、表現メタデータ、リダイレクト計画を 2,048 件生成する。3 桁の構文は abnf、共通クラスは HTTPStatus、送信せずにリダイレクトの選択は urllib、成功・リダイレクト応答は Node と比較する。番号の区分、未知の番号の扱い、本文、更新、ヘッダーの射影は別モデルで確認する。
- [HttpError](HttpError/Generate.lean) は失敗の観測を 1,024 組生成する。Allow、Content-Length、Upgrade は abnf、エラー番号の認識は Node、26 種類の原因の成立条件、チャレンジの向き、報告、再試行条件は JavaScript モデルと照合する。
- [Sse](Sse/Generate.lean) は 1,024 件のバイト列と分割位置を生成します。[Python](Sse/wire.py) で厳密な UTF-8 と送信側の文法を照合します。Node.js の `TextDecoder` と `MIMEType`、eventsource-parser のコールバックで、BOM、改行、チャンクごとの通知順と確定した ID を調べます。`retry` はコールバックの数値と元の十進表記から得た `BigInt` を照合します。オリジンと実行時の閉鎖状態は入力として与え、ブラウザは使いません。
- [Uri](Uri/Generate.lean) は 1,440 件を生成します。[Node.js](Uri/compare.mjs) が C++ と Python をそれぞれ起動し、正規化は C++ と直接比較します。成分を使うモデルには対象の入力と一緒にその成分を渡します。[uriparser](Uri/peer.cpp) で成分の境界、解決、ポート表記を保つ正規化を照合します。[Python](Uri/peer.py) では abnf の文法と標準の符号変換・アドレス・URL 処理を使います。台帳・既定値・別名の根拠・メディア型・アクセス制約は独立したモデルで比較します。IDNA は国際化ラベル 1 種を使い、DNS 問い合わせや通信は行いません。

各対象の既定シードは `20261221` です。不一致を単独で再現できるときは、文字や要求を削っても差が残る入力を表示します。同じコミットで表示されたシードを指定してください。

```sh
nix develop .#abnf -c env WEBLIB_SEED=42 lake test -- Abnf
nix develop .#jsonpointer -c env WEBLIB_SEED=42 lake test -- JsonPointer
nix develop .#jsonrpc -c env WEBLIB_SEED=42 lake test -- JsonRpc
nix develop .#uri -c env WEBLIB_SEED=42 lake test -- Uri
nix develop .#sse -c env WEBLIB_SEED=42 lake test -- Sse
nix develop .#http -c env WEBLIB_SEED=42 lake test -- Http
nix develop .#httptarget -c env WEBLIB_SEED=42 lake test -- HttpTarget
```

### ABNF の比較相手との相違

`x = <a date>` に CRLF を続けると、Python abnf 2.5.1 の `rfc5234.Rule` は規則列を拒否します。[RFC 5234 §4](https://www.rfc-editor.org/rfc/rfc5234.html#section-4) が認める `prose-val` が `element` の選択肢から抜けています。そこで接頭辞を含まない prose-val の例は両版とも `ABNFGrammarRule` の共通規則と比較し、[固定例](../examples/Abnf.lean)でも Lean の両版を検査します。Python 側の二つの入口は同じライブラリに属します。

### URI の比較範囲

基底 `x:/a` に対する `/.//g` では、uriparser は authority がなく `//` で始まるパスを文字列に戻すために `/.` を補います。[照合コード](Uri/peer.py)はその表記を確認してから成分を比較します。C 側では `x:a/../b` のパスの先頭の `/` が消え、基底 `x` に対する `X:g` では大小文字を区別します。この 2 種類の処理は [Python モデル](../docs/progress/comparisons.md#obs-Uri.rootless)で比較します。

### HTTP フィールド

Node HTTP で名前と値の文字集合を検査し、前後の SP と HTAB はアダプターで検査します。Fetch Headers は有効なフィールドのカンマ SP 結合と Set-Cookie の個別の値を観測します。単一値の重複、ほかの区切り方、空要素の上限、転送の例外、サイズ超過時の方針は独立モデルで照合します。登録表、安全な文脈、内容符号化の状態、MIME のパート間の改行は入力です。通信や内容形式の推測は行いません。

`a/b;x=1;X=2` を Node 24.22.3 の `new MIMEType(s).params` に渡すと、`x=1` だけが残ります。[RFC 9110 §5.6.6](https://www.rfc-editor.org/rfc/rfc9110.html#section-5.6.6) の構文は両方の出現を許し、値の意味は定義に委ねます。構文が正しい入力で、各名前の最初の値とメディアタイプの本体を Node と比較します。[独立モデル](Http/model.mjs)は全ての出現を照合し、[回帰例](../examples/Http.lean)でも両方を保持します。HTTP の構文判定には Node の寛容な MIME パーサーを使いません。

### 数字からなる登録名

Python abnf 2.5.1 は `Rule("Host").parse_all("0.0.0.01")` をオフセット 7 で拒否します。IPv4 に一致するのは接頭部だけで、[RFC 3986 §3.2.2](https://www.rfc-editor.org/rfc/rfc3986.html#section-3.2.2) と [RFC 9110 §7.2](https://www.rfc-editor.org/rfc/rfc9110.html#section-7.2) に従うとホスト全体は `reg-name` です。[比較コード](HttpTarget/compare.mjs)は末尾の成分に余分な先頭ゼロを含むこの形を生成し、相手の拒否を確認します。該当する Host と URI だけは JavaScript の判定と照合します。[固定例](../examples/HttpTarget.lean)でも名前を保持します。

### SSE の比較範囲

`lake exe progress verify` は[原文の文法](Sse/stream.abnf)と HTML の固定版を照合します。[検査コード](Sse/SseSuite.lean)は改行を CRLF に戻し、ABNF の両版で同一の文法が一つだけ得られることを確認し、すべての生成入力で `validWire` と受理判定を比べます。ここでは Weblib の ABNF 処理を共有します。独立した送信側の検査には [Python](Sse/wire.py) を使います。

[JavaScript モデル](Sse/compare.mjs)は最終 URL のオリジンと実行時の閉鎖状態を与え、`retry` のコールバック値を行から `BigInt` で求めた正確な値と対応付けます。コールバックの数値だけでは `9007199254740993` と丸めた値を区別できません。[固定の回帰テスト](../examples/Sse.lean)は Lean の例として実行し、生成件数には加えません。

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

共通の依存は Lean 4.37.1 と Bash です。JsonText 以外は Node.js 24、Abnf・Uri・Sse は Python 3、JsonSchema は GNU tar と gzip も使います。表の名前を指定すると一つの対象だけを実行できます。

```sh
lake test -- interop > coverage.md
lake test -- Greeting
WEBLIB_SEED=42 lake test -- JsonPointer
```

- `WEBLIB_ABNF_PEER` — Python 3 用の abnf 2.5.1 wheel のパス。未指定なら Abnf、Uri、Http 系の全スイート、Sse をスキップ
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

終了コード規約（`0`・`77`・その他の非ゼロ）、`WEBLIB_SEED` によるシード固定、最小反例の縮小、`observations` での比較元区分（`implementation` と `model`）については[外部照合・差分 PBT 規約](../policy/interop.ja.md)に従ってください。

`check.sh` の隣に [Greeting の例](Greeting/peer.nix)と同様に `peer.nix` を追加します。実行系を `packages` に、必要な固定データを `env` に指定します。Abnf・Uri・Sse は [abnf 2.5.1 の固定版](peers/abnf-2.5.1.nix)を共有し、それぞれが Python を指定しています。

[ランナー](../tools/WeblibTest.lean)は直下の `<対象>/check.sh` を探し、リポジトリのルートから Bash で実行します。[最小の例](Greeting/check.sh)は実行ファイルをビルドして比較を呼ぶ 2 行のスクリプトです。成功時に限り、標準出力へ `| 対象 | 結果 | 範囲 |` の形で行を出力できます。
