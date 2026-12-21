# JSON-RPC の引数を JSON Schema で検査する

[Weblib](../README.ja.md) · [English](README.md) · [Greeting.lean](Greeting.lean)

`greet` は `name` を受け取って挨拶を返すメソッドです。ここでは次の 3 件を一つのバッチにして送ります。リポジトリのルートで実行してください。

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

| 要求 | 応答 | 理由 |
| --- | --- | --- |
| `id: 1` | `Hello, Shin` | `name` は空でない文字列 |
| `id: 2` | `-32602` | `greet` は空の名前を受け付けない |
| `id` なし | なし | 引数に誤りがあっても通知には応答しない |

## 挨拶を作る関数の型

[`Greeting.lean`](Greeting.lean) から関数を一つ抜き出すと、入力は `input.Valid` です。

```lean
def greet (v : input.Valid) : String := "Hello, " ++ (name v).val
```

1. `input` は `name` だけを持つオブジェクトを要求します。値は長さ 1 以上の文字列です。
2. `handle` が引数を [`Value`](../Spec/JsonSchema/Value.lean) に変換して `input.check` に渡します。成功時に得られる `input.Valid` は値と条件を満たす証明の組です。
3. `name v` は文字列と、その文字列が入力の `name` にあり長さが 1 以上である証明を返します。`greet` は `.val` で文字列を取り出します。

この条件を選んだのはアプリケーションです。ID の対応と通知の扱いは [JSON-RPC](../docs/jsonrpc/README.ja.md) が決めます。`Greeting.hasName` が対象にするのは検査済みの値です。受信したテキストの読み取りやサーバー全体については[参照実装の証明範囲](../docs/jsonrpc/implementation.ja.md)を参照してください。

## 関連する例

- [Ping](JsonRpc/Ping.lean) — メソッドの契約を先に定義してハンドラが満たすことを証明する
- [Store](JsonRpc/Store.lean) — 通知による書き込みを次の要求で読み出す
- [`lake exe validate`](../docs/jsonschema/implementation.ja.md) — JSON で書いたスキーマを試す
