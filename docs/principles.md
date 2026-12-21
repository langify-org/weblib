# Design principles

[Weblib](../README.md) · [日本語](principles.ja.md) · [Guide](README.md)

Weblib expresses clauses as Lean definitions and proves consequences of those definitions. A reader should be able to understand a rule and use its consequences without studying a particular implementation.

## Relationships between definitions

JSON Schema defines [value equivalence](../Spec/JsonSchema/Equality.lean) in terms of structure and [schema satisfaction](../Spec/JsonSchema/Schema.lean) in terms of keywords.

[`Value.equivalent_iff`](../Spec/JsonSchema/Invariance.lean) connects the two definitions. Two values are equivalent exactly when every normalized schema gives them the same verdict. If any schema distinguishes the values, a single `const` test suffices.

## Choices left to implementations

Two JSON-RPC calls with the same ID still require two replies. [Section 6](https://www.jsonrpc.org/specification#batch) permits reordering. A set loses multiplicities and list equality fixes the order. A permutation captures precisely this freedom.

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
| [Impl](../Impl/JsonRpcLean/) | A [sequential server](../Impl/JsonRpcLean/Server/Dispatch.lean) with a [proof that its replies are permitted](../Impl/JsonRpcLean/Conformance.lean) |
| [Interop](../Interop/JsonRpc/) | Compare generated batches with an [independent model of sequential execution](../Interop/JsonRpc/store.mjs) |

A new subject can start with Spec alone. Computable definitions, such as the prescribed [escape rules](../Spec/JsonPointer/Token.lean), can live there too. Add implementation and comparison directories when there is corresponding work to include.

[Reviewing theorems and auditing axioms](../CONTRIBUTING.md)
