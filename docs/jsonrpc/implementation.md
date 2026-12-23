# JSON-RPC reference implementation

[Documentation](../README.md) · [Specification](README.md) · [日本語](implementation.ja.md)

The [theory](README.md) permits any batch response order. The reference server processes calls and emits replies in input order. Compare the permutation in [`Protocol.Batch.ids`](../../Spec/JsonRpc/Batch/Permutation.lean) with the equality in [`Semantics.Batch.ids`](../../examples/JsonRpcServer/Server/Laws.lean).

## A notification changes the next reply

Run the [example](../../examples/JsonRpc/Store.lean) from the repository root.

```sh
lake build JsonRpcServer
lake exe store <<'JSON'
[
  {"jsonrpc":"2.0","method":"put","params":["hello"]},
  {"jsonrpc":"2.0","method":"get","id":7}
]
JSON
```

```json
[{"id":7,"jsonrpc":"2.0","result":"hello"}]
```

The `put` notification sends no reply. The next call reads its effect. The cell lives for one document.

## Write a pure handler

| Purpose | Import |
| --- | --- |
| Protocol and theorems | `JsonRpc` |
| Codecs and round trips (`↔`) | `JsonRpcDecide` |
| Sample sequential server and conformance proof | `JsonRpcServer` |

```lean
import JsonRpcServer
open JsonRpc

def ping : Handler Id := fun call =>
  match call.method, call.params with
  | "ping", none => .ok (.str "pong")
  | "ping", _ => .error .invalidParams
  | _, _ => .error .methodNotFound

#eval serve ping r#"{"jsonrpc":"2.0","id":null,"method":"ping"}"#
#eval serve ping r#"{"jsonrpc":"2.0","method":"ping"}"#
```

The first request has ID `null`. The notification has no ID and returns `none`. Send no bytes in that case.

The [Ping proof](../../examples/JsonRpc/Ping.lean) specifies the expected outcomes independently in `api`.

## What each theorem covers

- The [codec proofs](../../Decide/JsonRpcDecide/Codec/Correctness.lean) show that decoding requests and responses is equivalent (`↔`) to the field predicates.
- [`Server.compliant`](../../examples/JsonRpcServer/Conformance.lean) proves that `Server.run` meets the contract induced by a pure handler. This implementation provides no `rpc.` extensions and returns −32601 for reserved requests.
- [`serveIO_correct`](../../examples/JsonRpcServer/Server/IO.lean) accounts for state transitions and output with one trace. Each call catches `IO.Error` and continues from the state reached at the throw.
- [`serveIO_conforms`](../../examples/JsonRpcServer/Conformance.lean) derives a permitted reply from that execution and relates it to the output string through [`Printed`](../../examples/JsonRpcServer/Wire/Printed.lean). The general extension theorem concerns permitted replies only. Effects may differ.

In `serveIO_conforms` the parsed input is `(Lean.Json.parse wire).toOption`. The contract permits results that the handler can return in some state. A read-after-write guarantee for [Store](../../examples/JsonRpc/Store.lean) would also have to relate the states of successive calls.

Review the correspondence between the standard and the predicates. The proofs rely on Lean's IO model, JSON parser, field lookup, string escaping and integer formatting. The [printing proof](../../examples/JsonRpcServer/Wire/Render.lean) leaves text round trips open. Method semantics, external termination, native execution, transport and delivery remain outside the guarantee.

## Verification

```sh
lake build JsonRpcServer
lake env lean --stdin <<'LEAN'
import JsonRpcServer
#print axioms JsonRpc.Protocol.Batch.ids
#print axioms JsonRpc.Server.compliant
#print axioms JsonRpc.serveIO_conforms
#print axioms JsonRpc.serveIO_correct
LEAN
lake test -- JsonRpc
```

[External comparisons and replay](../../Interop/README.md) · [Migration from jsonrpc](migration.md)
