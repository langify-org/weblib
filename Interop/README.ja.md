# 外部との照合

[Weblib](../README.ja.md) · [English](README.md) · [何を証明するか](../docs/principles.ja.md)

リポジトリのルートで `lake test -- interop` を実行すると、利用できる照合と未実行の照合が分かる。一つだけ選ぶ場合は下表の名前を指定する。

```sh
lake test -- interop > coverage.md
lake test -- Greeting
WEBLIB_SEED=42 lake test -- JsonPointer
```

| 名前 | 比較するもの | 外部の依存先 |
| --- | --- | --- |
| [Greeting](Greeting/batch.mjs) | 応答 ID、挨拶、引数エラー、通知への無応答 | Node.js |
| [JsonPointer](JsonPointer/keys.mjs) | ABNF から導出した復号器と独立に求めたキー列。空の経路と拒否も区別する | Node.js + [C++](JsonPointer/keys.cpp) |
| [JsonRpc](JsonRpc/store.mjs) | [逐次実行の例](../examples/JsonRpc/Store.lean)と状態遷移モデル。通知による更新も観測する | Node.js |
| [JsonSchema](JsonSchema/suite.mjs) | 同じ公式事例を文書評価と CLI に渡す。形式ごとの検査は別に集計する | Node.js の正規表現、[固定したテスト集](JsonSchema/upstream.json) |
| [JsonText](JsonText/Suite.lean) | バイト列の受理・拒否。期待値の指定がない事例は集計を分ける | [JSONTestSuite](../docs/json/implementation.ja.md) |

Linux ではリポジトリのルートで次のコマンドを使える。Nix は両方のテスト集と比較相手を固定する。

```sh
nix run .#coverage > coverage.md
nix run .#jsonschema
nix develop -c lake test -- JsonPointer
```

[Lean](WeblibInterop.lean) がポインターとバッチを生成し、不一致の入力を縮小する。Node.js が実行ファイルを呼び出して結果を比較する。Nix 環境では [nlohmann/json のアダプター](JsonPointer/keys.cpp) にも同じ入力を渡す。根を表す空の経路、各トークンの復号、構文の拒否を区別する。照合対象はポインターの構文で、文書内の参照先の探索は含まない。

Nix を使わない場合は Bash、Node.js 24、GNU tar、gzip を利用する。JsonSchema は初回に curl でテスト集を取得しハッシュを確認する。オフラインでは同じアーカイブを `WEBLIB_SCHEMA_SUITE` で指定する。JsonText は `WEBLIB_JSON_SUITE` に `test_parsing` ディレクトリを指定すると実行する。C++ との照合は `WEBLIB_POINTER_PEER` に実行ファイルを指定した場合に加わる。

## 結果の読み方

表は実行のたびに生成する。標準出力には表と集計、標準エラーにはビルドログと未対応の内訳が出る。規格ごとに分母が違うので総合点は付けない。

例えば [JSON Schema の format](../Spec/JsonSchema/Formats.lean) を見ると、三つの問いを区別できる。

| 問い | この版での答え |
| --- | --- |
| 何を証明したか | 各判定器の成功と対応する定義が同値。証明は `StringFormat.correct` にある |
| どの形式を提供しているか | 固定したテスト集で出題された 19 種類のうち 6 種類。日付、UUID、URI、URI 参照、JSON Pointer、相対 JSON Pointer |
| 何件を照合できたか | 810 件中 234 件で一致。残り 576 件は未対応 |

[照合用の実行ファイル](JsonSchema/Formats.lean)は全 `format-assertion` 事例を受け取り、未対応なら `null` を返す。これで不正な文字列を正しく拒否した `false` と区別できる。`provedFormats` に判定器と証明を追加すると次回から対応する事例が照合対象になる。

- 件数は各比較で観測した範囲を表す。例えば JSON Schema の文書評価は 1,392 件を判定し、CLI はそのうち 920 件を判定する。残り 472 件は CLI の未対応。これを規格全体の形式化率には換算しない。
- [差分 PBT](WeblibInterop.lean) は対象ごとに乱数を初期化する。相違があればシードと縮小した入力を表示する。同じリビジョンと Lean と Node.js の環境で `WEBLIB_SEED` を指定して再現する。
- 食い違いは調査の出発点になる。原典がどの観測を要求しているかを確認する。例えばバッチの応答順序はこの逐次実行例の性質で、[JSON-RPC の契約](../Spec/JsonRpc/Batch/Defs.lean)は順序の違いを許す。

## 照合を増やす

[ランナー](../tools/WeblibTest.lean)は直下の `<対象>/check.sh` を探し、リポジトリのルートから Bash で実行する。[最小の例](Greeting/check.sh)は実行ファイルをビルドして比較を呼ぶ二行。比較に使う言語、観測する値、入力の生成方法は対象ごとに決める。

実行した件数と除外した範囲を出力し、成功は終了コード 0、任意のデータが未指定なら 77、それ以外の不一致や実行失敗は別の非ゼロ値で返す。ランナーは対象ごとに集計する。

任意で標準出力に `| 対象 | 結果 | 範囲 |` の形で行を出せる。成功時にだけ表に載る。行がなければランナーが対象名と実行結果を表示する。
