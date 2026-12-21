# JSON-RPC types and method contracts

[Documentation](../README.md) · [日本語](design.ja.md) · [Specification index](README.md)

The application decides that `ping` returns `pong`. JSON-RPC determines which requests get replies and which information those replies preserve.

## A notification is a request

[Section 4.1](https://www.jsonrpc.org/specification#notification) defines notifications by omission of the ID. [Request](../../Spec/JsonRpc/Request.lean) makes the distinction explicit.

| JSON id | Lean | Server behavior |
| --- | --- | --- |
| Absent | `Request.notification c` | Send no reply for this call |
| `null` | `Request.withId .null c` | Reply with a null ID |
| String or number | `Request.withId id c` | Reply with the same ID |

A record with an optional ID carries the same information. The constructors let [Reply](../../Impl/JsonRpcLean/Server/Reply.lean) change type by pattern matching directly on the request. A handler sees only the method and parameters in `Call`. The server controls the ID.

In [Response](../../Spec/JsonRpc/Response.lean), `Outcome` selects exactly one of result and error. Two optional fields would require a separate proof of exclusivity.

## Why two batch relations?

Consider two requests with the same ID and a notification in a [batch](https://www.jsonrpc.org/specification#batch). A set of IDs would hide a missing reply.

For instance, calls with IDs `[7, 9, 7]` may receive replies in the order `[7, 7, 9]`. Returning only `[7, 9]` loses a reply.

- [Protocol.Batch](../../Spec/JsonRpc/Batch/Defs.lean) pairs each element with its optional reply and allows a final permutation. Its ID theorem preserves multiplicities.
- [Semantics.Batch](../../Impl/JsonRpcLean/Semantics/Trace.lean) records invocations in input order, including ordinary notifications. Its ID theorem proves list equality.
- [Semantics.Batch.refines](../../Impl/JsonRpcLean/Conformance.lean) extracts the pairing from the trace when each method result satisfies its contract.

Parameterizing the protocol by traces would require readers to understand a handler model before checking the standard. The refinement theorem keeps this choice local. A concurrent implementation could use the same `Protocol.Exchange`.

## Which contract does a server satisfy?

[Server.compliant](../../Impl/JsonRpcLean/Conformance.lean) derives the ordinary method contract from a pure handler. A handler that always fails can satisfy a contract derived from its own results.

[Ping](../../examples/JsonRpc/Ping.lean) independently requires a pong when ping has no parameters. Prove that the handler's permitted outcomes satisfy this contract for each call. [Compliant.weaken](../../Spec/JsonRpc/Server/Extensions.lean) lifts that proof to every input.

`serveIO_correct` relates a trace to state transitions. `serveIO_conforms` keeps only the outcomes attainable by each invocation. Read-after-write consistency requires a separate proof about the particular store.

Compare `api` and `handle` in [`Ping.compliant`](../../examples/JsonRpc/Ping.lean). For a `ping` with parameters, `api` requires error code `-32602`. The handler returns `invalidParams`. The proof must connect that result to the specified code.
