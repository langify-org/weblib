# JSON-RPC と JSON Schema を組み合わせる

[Weblib](../README.ja.md) · [English](README.md)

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

**なぜ応答は二つで、挨拶は一つなのか。** JSON-RPC は ID のない通知に応答しない。このメソッドの入力スキーマは空の名前を拒否する。[挨拶のコード](Greeting.lean)は、名前が存在し一文字以上あると証明できた値だけを受け取る。

```lean
def greet (v : input.Valid) : String := "Hello, " ++ (name v).val
```

この例では入力の仕様を Lean で直接定義する。手元の JSON Schema を試すには [`lake exe validate`](../docs/jsonschema/implementation.ja.md) を使う。

[Ping](JsonRpc/Ping.lean) はメソッドの契約を先に定める例。[Store](JsonRpc/Store.lean) は通知による状態の更新を示す。[証明の範囲](../docs/jsonrpc/implementation.ja.md)も参照。
