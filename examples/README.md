# Check JSON-RPC arguments with JSON Schema

[Weblib](../README.md) · [日本語](README.ja.md) · [Greeting.lean](Greeting.lean)

The `greet` method takes a name and returns a greeting. Run this batch of three requests from the repository root.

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

| Request | Reply | Reason |
| --- | --- | --- |
| `id: 1` | `Hello, Shin` | `name` is a nonempty string |
| `id: 2` | `-32602` | `greet` rejects an empty name |
| No `id` | None | A notification stays silent even when its arguments fail validation |

## The type of the greeting function

This excerpt from [`Greeting.lean`](Greeting.lean) shows the input type `input.Valid`.

```lean
def greet (v : input.Valid) : String := "Hello, " ++ (name v).val
```

1. `input` requires an object containing just one field, `name`, whose value is a string of length at least one.
2. `handle` converts the parameters to a [`Value`](../Spec/JsonSchema/Value.lean) and calls `input.check`. Success yields an `input.Valid`, a pair of the value and a proof that it satisfies the schema.
3. `name v` returns a string with evidence of the original lookup and the length bound. `greet` extracts the string through `.val`.

The application chooses the name constraint. [JSON-RPC](../docs/jsonrpc/README.md) governs IDs and notifications. `Greeting.hasName` concerns a value that has passed validation. See the [server proof boundaries](../docs/jsonrpc/implementation.md) for text input and the rest of the server.

## Related examples

- [Ping](JsonRpc/Ping.lean) — Prove a handler meets an independently defined method contract
- [Store](JsonRpc/Store.lean) — Read the effect of a notification in a later call
- [`lake exe validate`](../docs/jsonschema/implementation.md) — Try a schema written in JSON
