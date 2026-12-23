# Design principles

[Weblib](../README.md) · [日本語](principles.ja.md) · [Guide](README.md)

Weblib expresses clauses as Lean definitions and proves consequences of those definitions. A reader should be able to understand a rule and use its consequences without studying a particular implementation.

The [selection policy](../policy/scope.md) explains which rules we want to share across applications. The [target list](progress/targets.md) records planned work alongside the status of each document.

## Relationships between definitions

JSON Schema defines [value equivalence](../Spec/JsonSchema/Equality.lean) in terms of structure and [schema satisfaction](../Spec/JsonSchema/Schema.lean) in terms of keywords.

[`Value.equivalent_iff`](../Spec/JsonSchema/Invariance.lean) connects the two definitions. Two values are equivalent exactly when every normalized schema gives them the same verdict. If any schema distinguishes the values, a single `const` test suffices.

## Choices left to implementations

Two JSON-RPC calls with the same ID still require two replies. [Section 6](https://www.jsonrpc.org/specification#batch) permits reordering. A set loses multiplicities and list equality fixes the order. A permutation captures precisely this freedom.

Keep syntax, comparison and decisions about use separate. [RFC 3986 allows](../Spec/Uri/Authority.lean) `x://a:65536/`. [`Contact.port_bound`](../Spec/Uri/Access.lean) rules out a TCP connection under every `TcpPolicy` in our model. Normalization takes a scheme profile, while a connection decision needs resolved addresses and an access policy. [The example](../examples/Uri.lean) checks both sides of the boundary.

## Protocols with state

The same message can require a different reply after a state change. In a protocol model, identify the actors, the initial state and the permitted transitions. Specify what an observer can see and what a history records.

For example, consider a future model of [OAuth 2.0 §4.1.2](https://www.rfc-editor.org/rfc/rfc6749.html#section-4.1.2). Once an authorization code has been redeemed, the server must reject a second use. Revoking tokens previously issued from that code is a separate recommendation where possible. A predicate over the request alone cannot distinguish the two uses.

A proof for a sequential model assumes a particular order of events. Applying it to concurrent requests requires a separate argument about the state store. State any assumptions about time, transport and external cryptographic operations in the theorem or its documentation. A security claim also needs a threat model. Report a conformance proof and observations from test runs separately.

## Connecting implementations to specifications

A correctness statement identifies the function and its input domain. For example, a JSON Schema validator must accept every value satisfying the schema and reject every other value.

```lean
import JsonSchema
open JsonSchema

example (test : Schema → Value → Bool) :
    Conforms test ↔ ∀ s v, test s v = true ↔ s.Satisfies v :=
  Iff.rfl
```

The inputs here are a normalized `Schema` and a `Value`. Text parsing and document normalization have separate obligations. The [validator guide](jsonschema/implementation.md) records which stages have proofs.

## Repository structure

The following table traces JSON-RPC batches through the repository.

| Location | Batch example |
| --- | --- |
| [Spec](../Spec/JsonRpc/) | [`Protocol.Batch`](../Spec/JsonRpc/Batch/Defs.lean) defines permitted replies. [`Batch.ids`](../Spec/JsonRpc/Batch/Permutation.lean) preserves ID counts |
| [Decide](../Decide/JsonRpcDecide/) | [`Request.decode_correct`](../Decide/JsonRpcDecide/Codec/Correctness.lean) proves `↔` equivalence for envelope decoding |
| [examples](../examples/JsonRpcServer/) | A sample [sequential server](../examples/JsonRpcServer/Server/Dispatch.lean) with a one-way [conformance proof](../examples/JsonRpcServer/Conformance.lean) |
| [Interop](../Interop/JsonRpc/) | Compare generated batches with an [independent model of sequential execution](../Interop/JsonRpc/store.mjs) (uncredited in `Interop %`) |

A new subject can start with `Spec/` alone. Prescribed syntactic codecs, such as [escape rules](../Spec/JsonPointer/Token.lean), can live there too. Add `Decide/` and `Interop/` directories when adding `↔` decision procedures and external peer comparisons.

[Reviewing theorems and auditing axioms](../CONTRIBUTING.md)
