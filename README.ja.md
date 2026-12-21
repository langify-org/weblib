# Weblib

[English](README.md) · **日本語** · [設計思想](docs/principles.ja.md)

Web の規格を Lean 4 で読んで、実行して、証明するライブラリ。規格ごとに、許される振る舞いを表す定義と、実際に動くコードがその定義を満たすことを示す定理を置く。

## 名前を受け取って挨拶する

Lean 4.37.1 でリポジトリのルートから実行する。

```sh
lake exe greet <<'JSON'
[
  {"jsonrpc":"2.0","id":1,"method":"greet","params":{"name":"Shin"}},
  {"jsonrpc":"2.0","id":2,"method":"greet","params":{"name":""}},
  {"jsonrpc":"2.0","method":"greet","params":{}}
]
JSON
```

```json
[
  {"id":1,"jsonrpc":"2.0","result":"Hello, Shin"},
  {"error":{"code":-32602,"message":"Invalid params"},"id":2,"jsonrpc":"2.0"}
]
```

**なぜ応答は二つで、挨拶は一つなのか。** JSON-RPC は ID のない通知に応答しない。JSON Schema は空の名前を拒否する。[挨拶のコード](examples/Greeting.lean)は、名前が存在し一文字以上あると証明できた値だけを受け取る。

```lean
def greet (v : input.Valid) : String := "Hello, " ++ (name v).val
```

この例では入力の仕様を Lean で直接定義する。手元の JSON Schema を試すには [`lake exe validate`](docs/jsonschema/README.ja.md) を使う。

## どこから読むか

| 規格 | 何を満たせばよいか | 実装と証明 |
| --- | --- | --- |
| [JSON-RPC 2.0](docs/jsonrpc/README.ja.md) | [`Protocol.Exchange`](JsonRpc/Server/Defs.lean) が入力と許される応答を結ぶ | [`Server.compliant` と `serveIO_conforms`](JsonRpcLean/Conformance.lean) |
| [JSON Schema Draft 2020-12 の一部](docs/jsonschema/README.ja.md) | [`Schema.Satisfies`](JsonSchema/Schema.lean) が値の満たす条件を表す | [`validate_iff` と `check_iff`](JsonSchemaLean/Correctness.lean) |

`import Weblib` で両方の仕様を読める。個別に使うときは `JsonRpc` または `JsonSchema`、実装と証明も使うときは `JsonRpcLean` または `JsonSchemaLean` を import する。それぞれ単独で使える。外部の Lean パッケージへの依存はない。

[langify-org/jsonrpc](https://github.com/langify-org/jsonrpc) の履歴を引き継いでいる。Lake パッケージ名は `weblib` に変わり、JSON-RPC の import 名はそのまま。[導入と移行](docs/jsonrpc/implementation.ja.md)を参照。

## 導入

Lean 4.37.1 のプロジェクトの `lakefile.toml` に以下を追加し、`lake update weblib` を実行する。使いたいモジュールを import して `lake build` でビルドできる。

```toml
[[require]]
name = "weblib"
git = "https://github.com/langify-org/weblib.git"
rev = "0b30c6c27e25c2cd87b32cbf663adc734099a94c"
```

既に `jsonrpc` に依存している場合はその項目を置き換える。両パッケージに同じ JSON-RPC モジュールが含まれるためだ。

## 確かめる

```sh
lake build
bash tests/check.sh
```

[検査](tests/check.sh)には Python 3.10 以降を使い、初回に[固定した公式テスト集](tests/jsonschema/upstream.json)を取得する。Linux では `nix flake check` でも実行できる。

証明は Lean で定義した仕様に対するもの。原文の解釈、JSON の読み取り、スキーマの変換、ネイティブ実行には別に確認が必要な部分がある。[設計思想と信頼の前提](docs/principles.ja.md)から、各定理の仮定と外部検査をたどれる。
