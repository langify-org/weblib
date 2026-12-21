# JSON-RPC reference implementation

[Documentation](../README.md) · [Specification](README.md) · [日本語](implementation.ja.md)

This server remembers one value. Write it with a notification and read it back with a call to observe the effect of a request that receives no reply.

The [theory](README.md) permits any batch response order. The reference server processes calls and emits replies in input order. Compare the permutation in [`Protocol.Batch.ids`](../../Spec/JsonRpc/Batch/Permutation.lean) with the equality in [`Semantics.Batch.ids`](../../Impl/JsonRpcLean/Server/Laws.lean).

## A notification changes the next reply

Run the [example](../../examples/JsonRpc/Store.lean) from the repository root.

```sh
lake build JsonRpcLean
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
| Codecs and round trips | `JsonRpcLean.Codec.Laws` |
| Reference server and conformance proof | `JsonRpcLean` |

```lean
import JsonRpcLean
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

- The [codec proofs](../../Impl/JsonRpcLean/Codec/Correctness.lean) show that decoding requests and responses is equivalent to the field predicates.
- [`Server.compliant`](../../Impl/JsonRpcLean/Conformance.lean) proves that `Server.run` meets the contract induced by a pure handler. This implementation provides no `rpc.` extensions and returns −32601 for reserved requests.
- [`serveIO_correct`](../../Impl/JsonRpcLean/Server/IO.lean) accounts for state transitions and output with one trace. Each call catches `IO.Error` and continues from the state reached at the throw.
- [`serveIO_conforms`](../../Impl/JsonRpcLean/Conformance.lean) derives a permitted reply from that execution and relates it to the output string through [`Printed`](../../Impl/JsonRpcLean/Wire/Printed.lean). The general extension theorem concerns permitted replies only. Effects may differ.

In `serveIO_conforms` the parsed input is `(Lean.Json.parse wire).toOption`. The contract permits results that the handler can return in some state. A read-after-write guarantee for [Store](../../examples/JsonRpc/Store.lean) would also have to relate the states of successive calls.

Review the correspondence between the standard and the predicates. The proofs rely on Lean's IO model, JSON parser, field lookup, string escaping and integer formatting. The [printing proof](../../Impl/JsonRpcLean/Wire/Render.lean) leaves text round trips open. Method semantics, external termination, native execution, transport and delivery remain outside the guarantee.

## Verification

```sh
lake build JsonRpcLean
lake env lean --stdin <<'LEAN'
import JsonRpcLean
#print axioms JsonRpc.Protocol.Batch.ids
#print axioms JsonRpc.Server.compliant
#print axioms JsonRpc.serveIO_conforms
#print axioms JsonRpc.serveIO_correct
LEAN
lake test -- JsonRpc
```

The [interop check](../../Interop/JsonRpc/store.mjs) reads native output in Node.js, covering decimals, Unicode and control characters.

Run `lake test -- proofs` for the Ping proof and the library axiom audit. On a mismatch with the Node.js model the comparison reports a seed and a reduced batch. Replay with a seed such as `WEBLIB_SEED=42 lake test -- JsonRpc`.

## Migrate from the jsonrpc package

Follow the [Weblib installation instructions](../../README.md#use-weblib-in-lean). Projects using the previous `jsonrpc` package can keep their imports.

Replace `Message.request` with `Request.withId` and `Message.notification` with `Request.notification`. Update patterns from `.request` to `.withId`. The namespace stays `JsonRpc`.
