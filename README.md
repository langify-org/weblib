# jsonrpc

**English** · [日本語](README.ja.md)

A formalization of [JSON-RPC 2.0](https://www.jsonrpc.org/specification) in Lean 4.

```lean
import JsonRpc
open JsonRpc

#check Protocol.Exchange
#check Compliant
#check Compliant.notification_silent
```

An exchange relates an input to an allowed reply. A server is [compliant](JsonRpc/Server/Defs.lean) if its reply is allowed for every input.

| Section | Definitions and theorems |
| --- | --- |
| §4 | [Requests and notifications](JsonRpc/Request.lean) · [ID correlation and silence](JsonRpc/Server/Laws.lean) |
| §5 | [Responses and errors](JsonRpc/Response.lean) |
| §6 | [Batches](JsonRpc/Batch/Defs.lean) · [Permutations and repeated IDs](JsonRpc/Batch/Permutation.lean) |
| §8 | [Reserved methods](JsonRpc/Extensions.lean) · [Changing extensions](JsonRpc/Server/Extensions.lean) |

Build the theory alone with `lake build JsonRpc`. For the reference server, use `import JsonRpcLean`.

[Example](Examples.lean) · [Conformance proof](JsonRpcLean/Conformance.lean) · [Usage and proof boundaries](docs/implementation.md)
