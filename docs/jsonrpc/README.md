# JSON-RPC 2.0

[Weblib](../../README.md) · **English** · [日本語](README.ja.md)

A formalization of [JSON-RPC 2.0](https://www.jsonrpc.org/specification) in Lean 4.

```lean
import JsonRpc
open JsonRpc

#check Request.withId
#check Request.notification
#check Protocol.Exchange
#check Compliant
#check Compliant.notification_silent
```

An exchange relates an input to an allowed reply. A server is [compliant](../../JsonRpc/Server/Defs.lean) if its reply is allowed for every input.

| Section | Definitions and theorems |
| --- | --- |
| §4 | [Requests and notifications](../../JsonRpc/Request.lean) · [ID correlation and silence](../../JsonRpc/Server/Laws.lean) |
| §5 | [Responses and errors](../../JsonRpc/Response.lean) |
| §6 | [Batches](../../JsonRpc/Batch/Defs.lean) · [Permutations and repeated IDs](../../JsonRpc/Batch/Permutation.lean) |
| §8 | [Reserved methods](../../JsonRpc/Extensions.lean) · [Changing extensions](../../JsonRpc/Server/Extensions.lean) |

Build the theory alone with `lake build JsonRpc`. For the reference server, use `import JsonRpcLean`.

## Try it

With Lean 4.37.1, run `bash tests/check.sh` to check the proofs and compare the native server with an independent model.

- [Ping](../../examples/JsonRpc/Ping.lean) specifies the expected reply first, then proves server conformance.
- [Store](../../examples/JsonRpc/Store.lean) runs a notification that changes a later reply.
- [Design decisions](design.md) explains why the theory and reference server each define a batch relation.

[Installation, migration and proof boundaries](implementation.md) · [Conformance proof](../../implementations/JsonRpcLean/Conformance.lean)
