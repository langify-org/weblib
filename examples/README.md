# Combining JSON-RPC and JSON Schema

[Weblib](../README.md) · [日本語](README.ja.md)

Run from the repository root with Lean 4.37.1.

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

**Why two replies and only one greeting?** JSON-RPC keeps notifications silent. The input schema for this method rejects the empty name. The [greeting function](Greeting.lean) accepts a value with evidence that a name exists and has at least one character.

```lean
def greet (v : input.Valid) : String := "Hello, " ++ (name v).val
```

This example defines the input schema directly in Lean. To try a JSON Schema document, run [`lake exe validate`](../docs/jsonschema/implementation.md).

[Ping](JsonRpc/Ping.lean) starts from an independent method contract. [Store](JsonRpc/Store.lean) shows a notification changing state. See the [proof boundaries](../docs/jsonrpc/implementation.md).
