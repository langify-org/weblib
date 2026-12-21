# 外部との照合

[Weblib](../README.ja.md) · [English](README.md) · [何を証明するか](../docs/principles.ja.md)

リポジトリのルートで `lake test -- interop` を実行すると、利用できる照合と未実行の照合が分かる。一つだけ選ぶ場合は下表の名前を指定する。

```sh
lake test -- Greeting
WEBLIB_SEED=42 lake test -- JsonPointer
```

| 名前 | 比較するもの | 外部の依存先 |
| --- | --- | --- |
| [Greeting](Greeting/batch.mjs) | 応答 ID、挨拶、引数エラー、通知への無応答 | Node.js |
| [JsonPointer](JsonPointer/python.py) | ABNF から導出した復号器と独立に求めたキー列。空の経路と拒否も区別する | Python |
| [JsonRpc](JsonRpc/store.py) | [逐次実行の例](../examples/JsonRpc/Store.lean)と状態遷移モデル。通知による更新も観測する | Python |
| [JsonSchema](JsonSchema/suite.py) | 同じ公式事例を文書評価と CLI に渡す。形式ごとの検査は別に集計する | Python、Node.js の正規表現、[固定したテスト集](JsonSchema/upstream.json) |
| [JsonText](JsonText/Suite.lean) | バイト列の受理・拒否。期待値の指定がない事例は集計を分ける | [JSONTestSuite](../docs/json/implementation.ja.md) |

Python は 3.10 以降、Node.js は 24 で確認。JsonSchema は初回にアーカイブを取得してハッシュを確認する。オフラインでは `WEBLIB_SCHEMA_SUITE` に同じアーカイブを指定する。JsonText は `WEBLIB_JSON_SUITE` に `test_parsing` ディレクトリを指定した場合に実行する。

## 結果の読み方

- 件数は各比較で観測した範囲を表す。例えば JSON Schema の文書評価は 1,392 件を判定し、CLI はそのうち 920 件を判定する。残り 472 件は CLI の未対応。これを規格全体の形式化率には換算しない。
- [差分 PBT](pbt.py) は対象ごとに乱数を初期化する。相違があればシードと縮小した入力を表示する。同じリビジョンと Python 環境で `WEBLIB_SEED` を指定して再現する。
- 食い違いは調査の出発点になる。原典がどの観測を要求しているかを確認する。例えばバッチの応答順序はこの逐次実行例の性質で、[JSON-RPC の契約](../Spec/JsonRpc/Batch/Defs.lean)は順序の違いを許す。

## 照合を増やす

[ランナー](../tools/WeblibTest.lean)は直下の `<対象>/check.sh` を探し、リポジトリのルートから Bash で実行する。[最小の例](Greeting/check.sh)は実行ファイルをビルドして比較を呼ぶ二行。比較に使う言語、観測する値、入力の生成方法は対象ごとに決める。

実行した件数と除外した範囲を出力し、成功は終了コード 0、任意のデータが未指定なら 77、それ以外の不一致や実行失敗は別の非ゼロ値で返す。ランナーは対象ごとに集計する。
