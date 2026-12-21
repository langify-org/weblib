# 外部照合の実行と読み方

[Weblib](../README.ja.md) · [English](README.md) · [何を証明するか](../docs/principles.ja.md)

外部照合は Weblib の実行結果を別の実装や公開された事例と比較します。リポジトリのルートで次を実行すると、[README](../README.ja.md) の件数を再現できます。Linux の Nix 環境で比較相手とテスト集の版を固定しています。

```sh
nix run .#coverage > coverage.md
```

`coverage.md` に比較ごとの結果と実行・未実行・失敗の集計が入ります。ビルドログと未対応の内訳は標準エラーに出ます。

| 名前 | 比較するもの | 外部の依存先 |
| --- | --- | --- |
| [Greeting](Greeting/batch.mjs) | 応答 ID、挨拶、引数エラー、通知への無応答 | Node.js |
| [JsonPointer](JsonPointer/keys.mjs) | ABNF から導出した復号器と独立に求めたキー列。空の経路と拒否も区別する | Node.js と任意の [C++](JsonPointer/keys.cpp) |
| [JsonRpc](JsonRpc/store.mjs) | [逐次実行の例](../examples/JsonRpc/Store.lean)と状態遷移モデル。通知による更新も観測する | Node.js |
| [JsonSchema](JsonSchema/suite.mjs) | 同じ公式事例を文書評価と CLI に渡す。形式ごとの検査は別に集計する | Node.js の正規表現、[固定したテスト集](JsonSchema/upstream.json) |
| [JsonText](JsonText/Suite.lean) | バイト列の受理・拒否。期待値の指定がない事例は集計を分ける | [JSONTestSuite](../docs/json/implementation.ja.md) |

## 差分 PBT の対象と再現方法

[入力生成と縮小](WeblibInterop.lean)は Lean で行います。Node.js が入力を実行ファイルへ渡し、結果を比較します。

- [JsonPointer](JsonPointer/Generate.lean) は 128 個の文字列を生成します。復号したキー列、ルートを表す空の列、構文エラーを区別します。Nix では [nlohmann/json](JsonPointer/keys.cpp) にも同じ入力を渡します。文書内に参照先が存在するかは調べません。
- [JsonRpc](JsonRpc/Generate.lean) は 1〜24 要素のバッチを 48 個生成します。状態の変化は後続の `get` の応答で観測します。入力順の応答を期待するのは、この逐次サーバーの選択です。[規格](../Spec/JsonRpc/Batch/Defs.lean)は順序の変更を許しています。

各対象の既定シードは `20261221` です。不一致を単独で再現できるときは、文字や要求を削っても差が残る入力を表示します。同じコミットで表示されたシードを指定してください。

```sh
nix develop -c env WEBLIB_SEED=42 lake test -- JsonPointer
nix develop -c env WEBLIB_SEED=42 lake test -- JsonRpc
```

## 公開テスト集で数えているもの

[JSONTestSuite](../docs/json/implementation.ja.md) には受理・拒否が指定された 283 件と、どちらも認める 35 件があります。後者は結果だけを記録します。

[JSON Schema](JsonSchema/suite.mjs) では同じ 1,392 件を 2 通りに評価します。さらに `format` の判定器を独立に調べます。

| 対象 | 一致 | 未対応 |
| --- | ---: | ---: |
| [文書評価](../docs/jsonschema/document.ja.md) | 1,392 | 0 |
| [`validate`](../docs/jsonschema/implementation.ja.md) | 920 | 472 |
| [`format`](../docs/standards/formats.ja.md) | 234 | 576 |

[形式の照合](JsonSchema/Formats.lean)で `false` は文字列の拒否、`null` は判定器がないことを表します。[`provedFormats`](../Spec/JsonSchema/Formats.lean) に判定器と証明を追加すると、次回からその形式も照合できます。

## Nix を使わずに実行する

Lean 4.37.1、Bash、Node.js 24、GNU tar、gzip を使います。表の名前を指定すると一つの対象だけを実行できます。

```sh
lake test -- interop > coverage.md
lake test -- Greeting
WEBLIB_SEED=42 lake test -- JsonPointer
```

- `WEBLIB_JSON_SUITE` — JSONTestSuite の `test_parsing` ディレクトリ。未指定なら JsonText をスキップ
- `WEBLIB_SCHEMA_SUITE` — 固定版のアーカイブ。未指定なら初回に curl で取得してハッシュを確認
- `WEBLIB_POINTER_PEER` — C++ で書いた比較用実行ファイルのパス。未指定なら JavaScript だけで比較

## 照合を増やす

[ランナー](../tools/WeblibTest.lean)は直下の `<対象>/check.sh` を探し、リポジトリのルートから Bash で実行する。[最小の例](Greeting/check.sh)は実行ファイルをビルドして比較を呼ぶ二行。比較に使う言語、観測する値、入力の生成方法は対象ごとに決める。

実行した件数と除外した範囲を出力し、成功は終了コード 0、任意のデータが未指定なら 77、それ以外の不一致や実行失敗は別の非ゼロ値で返す。ランナーは対象ごとに集計する。

任意で標準出力に `| 対象 | 結果 | 範囲 |` の形で行を出せる。成功時にだけ表に載る。行がなければランナーが対象名と実行結果を表示する。
