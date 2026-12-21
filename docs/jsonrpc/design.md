# Design decisions

[Documentation](../README.md) · [日本語](design.ja.md) · [Specification index](README.md)

Two calls with the same ID may receive replies in either order. Collapsing the two replies into one loses information. This chapter explains how the types express that distinction and which choices the server makes.

## A notification is a request

[Section 4.1](https://www.jsonrpc.org/specification#notification) defines notifications by omission of the ID. [Request](../../Spec/JsonRpc/Request.lean) makes the distinction explicit.

| JSON id | Lean | Server behavior |
| --- | --- | --- |
| Absent | `Request.notification c` | Keep the effects and discard the result |
| `null` | `Request.withId .null c` | Reply with a null ID |
| String or number | `Request.withId id c` | Reply with the same ID |

A record with an optional ID carries the same information. The constructors let [Reply](../../Impl/JsonRpcLean/Server/Reply.lean) change type by pattern matching directly on the request. A handler sees only the method and parameters in `Call`. The server controls the ID.

In [Response](../../Spec/JsonRpc/Response.lean), `Outcome` selects exactly one of result and error. Two optional fields would require a separate proof of exclusivity.

## Why two batch relations?

Consider two requests with the same ID and a notification in a [batch](https://www.jsonrpc.org/specification#batch). A set of IDs would hide a missing reply.

- [Protocol.Batch](../../Spec/JsonRpc/Batch/Defs.lean) pairs each element with its optional reply and allows a final permutation. Its ID theorem preserves multiplicities.
- [Semantics.Batch](../../Impl/JsonRpcLean/Semantics/Trace.lean) records invocations in input order, including ordinary notifications. Its ID theorem proves list equality.
- [Semantics.Batch.refines](../../Impl/JsonRpcLean/Conformance.lean) extracts the pairing from the trace when each method result satisfies its contract.

Parameterizing the protocol by traces would require readers to understand a handler model before checking the standard. The refinement theorem keeps this choice local. A concurrent implementation could use the same `Protocol.Exchange`.

## Which contract does a server satisfy?

[Server.compliant](../../Impl/JsonRpcLean/Conformance.lean) derives the ordinary method contract from a pure handler. A handler that always fails can satisfy a contract derived from its own results.

[Ping](../../examples/JsonRpc/Ping.lean) independently requires a pong when ping has no parameters. Prove that the handler's permitted outcomes satisfy this contract for each call. [Compliant.weaken](../../Spec/JsonRpc/Server/Extensions.lean) lifts that proof to every input.

`serveIO_correct` relates a trace to state transitions. `serveIO_conforms` keeps only the outcomes attainable by each invocation. Read-after-write consistency requires a separate proof about the particular store.
