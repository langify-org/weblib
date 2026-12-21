# Design and proof scope

[Weblib](../README.md) · [日本語](principles.ja.md) · [Guide](README.md)

A Weblib chapter starts with **a definition of a rule and theorems that follow from it**. For example, we can study equality in JSON Schema before choosing how to implement a validator.

## A result about the specification

The objects `{"a":1,"b":2}` and `{"b":2,"a":1}` have different key orders. JSON Schema considers them equivalent. Can a schema tell them apart?

```lean
import JsonSchema
open JsonSchema

example (v w : Value) (h : v.Equivalent w) (s : Schema) :
    s.Satisfies v ↔ s.Satisfies w :=
  Value.equivalent_iff.mp h s
```

Here `Schema` represents normalized, reference-free conditions. Every such condition gives equivalent values the same verdict. The proof uses the forward implication (`.mp`) of [`Value.equivalent_iff`](../Spec/JsonSchema/Invariance.lean).

The converse matters too. If two values are inequivalent, a single `const` test can distinguish them. This connects two independently stated definitions, [value equivalence](../Spec/JsonSchema/Equality.lean) and [schema satisfaction](../Spec/JsonSchema/Schema.lean).

## What a validator needs to prove

[`Conforms test`](../Spec/JsonSchema/Conformance.lean) states a requirement on a function `test`.

```lean
import JsonSchema
open JsonSchema

example (test : Schema → Value → Bool) :
    Conforms test ↔ ∀ s v, test s v = true ↔ s.Satisfies v :=
  Iff.rfl
```

The example unfolds the definition using `Iff.rfl`. For a particular function we still need both implications.

1. Every value the validator accepts satisfies the schema.
2. The validator accepts every value that satisfies the schema.

A function returning `false` everywhere meets the first requirement. The reference implementation proves both in [`Schema.validate_conforms`](../Impl/JsonSchemaLean/Correctness.lean). The theorem `Conforms.agree` then gives equality of any two functions meeting this contract.

Notice the input types `Schema` and `Value`. The [CLI](jsonschema/implementation.md) builds these from text. Correctness of those conversions needs its own proof.

## Preserve choices the standard allows

Two JSON-RPC calls with the same ID still require two replies. [Section 6](https://www.jsonrpc.org/specification#batch) permits reordering. A set loses multiplicities and list equality fixes the order. A permutation captures precisely this freedom.

| Location | Batch example |
| --- | --- |
| [Spec](../Spec/JsonRpc/) | [`Protocol.Batch`](../Spec/JsonRpc/Batch/Defs.lean) defines permitted replies. [`Batch.ids`](../Spec/JsonRpc/Batch/Permutation.lean) preserves ID counts |
| [Impl](../Impl/JsonRpcLean/) | A [sequential server](../Impl/JsonRpcLean/Server/Dispatch.lean) with a [proof that its replies are permitted](../Impl/JsonRpcLean/Conformance.lean) |
| [Interop](../Interop/JsonRpc/) | Compare generated batches with an [independent model of sequential execution](../Interop/JsonRpc/store.mjs) |

A new subject can start with Spec alone. Computable definitions, such as the prescribed [escape rules](../Spec/JsonPointer/Token.lean), can live there too. Add implementation and comparison directories when there is corresponding work to include.

## Review and verification

1. **Read the source.** Check the edition, clause and strength of each requirement. For example, [JSON](json/README.md) recommends unique names and receivers can differ in how they handle duplicates.
2. **Read the theorem type.** Identify hypotheses and excluded inputs. Look for independent contracts such as [Ping](../examples/JsonRpc/Ping.lean).
3. **Trace the executable.** Locate the exact function from the theorem. Check surrounding conversions, external I/O, compilation and runtime behavior separately.

Inspect the definition, theorem type and axiom dependencies from the repository root.

```sh
lake build JsonSchemaLean
lake env lean --stdin <<'LEAN'
import JsonSchemaLean
#print JsonSchema.Conforms
#check JsonSchema.Schema.validate_conforms
#print axioms JsonSchema.Schema.validate_conforms
LEAN
```

- `lake test -- spec` audits [Weblib](../Weblib.lean) and each Spec module. Their direct imports are limited to the specifications and the bundled `Init`, `Std` and `Lean` modules.
- `lake test -- proofs` adds Impl and Greeting to the [audit](../tools/AuditAll.lean). It also checks the examples except for the optional Mathlib connection.

Both commands [audit transitive axiom dependencies](../tools/WeblibAudit.lean), allowing only `propext`, `Classical.choice` and `Quot.sound`. Lean’s kernel checks proofs relative to definitions. Reviewers judge how faithfully those definitions capture the source text.
