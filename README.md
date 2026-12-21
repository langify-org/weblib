# Weblib

**English** · [日本語](README.ja.md) · [Design principles](docs/principles.md) · [Map of standards](docs/standards/README.md)

**Weblib is a library of formal specifications and theorems for Web standards in Lean 4.**

## What distinguishes two JSON texts?

`1` and `1.0` denote the same number in JSON Schema. More generally, whenever a normalized schema distinguishes two texts, a single `const` test already distinguishes them.

[The theorem `acceptsText_iff_const`](Spec/JsonSchema/FromText.lean) also covers inputs that fail to denote an instance. If both fail, every schema rejects both. The proof uses [instance equality](Spec/JsonSchema/Invariance.lean) and [text interpretation](Spec/JsonText/Model.lean) without choosing a parser.

## Which choices belong to an implementation?

When must two implementations of the same standard agree?

For JSON Schema, two validators must agree on whether a given instance satisfies a given normalized schema. Here is the claim in Lean.

```lean
import Weblib
open JsonSchema

example {f g : Schema → Value → Bool}
    (hf : Conforms f) (hg : Conforms g) : f = g :=
  hf.agree hg
```

[`Conforms`](Spec/JsonSchema/Conformance.lean) requires a positive answer exactly when [`Satisfies`](Spec/JsonSchema/Schema.lean) holds, for every normalized schema and value. This determines the whole Boolean function. Running time and diagnostic messages fall outside its type.

JSON-RPC servers can reply to the same batch in different orders. The [permutation theorem](Spec/JsonRpc/Batch/Permutation.lean) shows that the number of replies for each ID is preserved across reorderings.

## Follow a standard

Read across from a guide to [definitions and theorems](Spec/), [reference implementations and conformance proofs](Impl/) and [external comparisons](Interop/README.md). A dash means there is no separate implementation or dedicated comparison. Some mathematical definitions compute directly.

| Standard and guide | Spec | Impl | Interop |
| --- | --- | --- | --- |
| [ABNF · RFC 5234](docs/standards/porting.md) | [Derivations](Spec/Abnf.lean) and [typed syntax](Spec/Abnf/Codec.lean) | — | — |
| [UTF-8 · RFC 3629](docs/standards/addresses.md) | [Byte grammar and Lean encoding](Spec/Utf8.lean) | — | — |
| [URI · RFC 3986](docs/standards/addresses.md) | [Reference resolution](Spec/Uri.lean) | — | — |
| [JSON · RFC 8259](docs/json/README.md) | [Texts and trees](Spec/JsonText.lean) | [Exact parser](Impl/JsonTextLean.lean) | [JSONTestSuite](Interop/JsonText/) |
| [JSON Pointer · RFC 6901](docs/standards/porting.md) | [Selection](Spec/JsonPointer.lean) and [decoder agreement](Spec/JsonPointer/Derived.lean) | — | [Decoded keys](Interop/JsonPointer/) |
| [JSON Schema · 2020-12](docs/jsonschema/README.md) | [Documents](Spec/JsonSchema/Document.lean) and [predicates](Spec/JsonSchema/Schema.lean) | [Normalized validation](Impl/JsonSchemaLean/Correctness.lean) | [Upstream fixtures](Interop/JsonSchema/) |
| [JSON-RPC 2.0](docs/jsonrpc/README.md) | [Permitted replies](Spec/JsonRpc/Server/Defs.lean) | [Sequential server](Impl/JsonRpcLean/Conformance.lean) | [Stateful batches](Interop/JsonRpc/) |

JSON Schema and JSON-RPC share [one rule for interpreting JSON](Spec/JsonText/Model.lean). They can ask different questions about the same input. Neither imports the other.

[From bytes to a schema location](docs/standards/addresses.md) follows the key `京/a` through UTF-8, URI, JSON Pointer and Schema. Each guide connects clauses to public definitions, theorems and open questions. The [design principles](docs/principles.md) explain how to write and review a formalization.

## Port a standard to Lean

The [porting guide](docs/standards/porting.md) reads RFC productions with `abnf%` and proves examples and counterexamples with `by prove_abnf`. For finitely expandable rules, [`Abnf.codec`](Spec/Abnf/Codec.lean) derives a syntax type, parser, printer and correctness proofs together. For prose, choose a type from observable inputs and outputs. See [JSON Pointer](examples/JsonPointer.lean) and [JSON-RPC notifications](Spec/JsonRpc/Request.lean).

Use the [map of standards](docs/standards/README.md) to identify the next definition, [trace a citation](docs/standards/references.md) to check its edition, and [compare Std and Mathlib](docs/standards/reuse.md) for reusable parts.

## Installation

Add this dependency to a Lean 4.37.1 project's `lakefile.toml` and run `lake update weblib`. Weblib has no external Lean package dependencies.

```toml
[[require]]
name = "weblib"
git = "https://github.com/langify-org/weblib.git"
rev = "d9f0b14d875a31298c35795f9054b5a65517baa6"
```

`import Weblib` loads the specifications and theorems. Public module names are unchanged by the directory layout.

- For one theory, import `Abnf`, `Utf8`, `Uri`, `JsonText`, `JsonPointer`, `JsonRpc` or `JsonSchema`.
- Use `Abnf.Notation` for transcription, `Abnf.Witness` for proof search, `Abnf.Decision` for membership and `Abnf.Codec` for typed syntax.
- Import [`JsonTextLean`](docs/json/implementation.md), [`JsonRpcLean`](docs/jsonrpc/implementation.md) or [`JsonSchemaLean`](docs/jsonschema/implementation.md) for the corresponding reference implementation. When [migrating from jsonrpc](docs/jsonrpc/implementation.md), replace the old dependency and keep the imports.

## Verification

Run from the repository root. The Lean toolchain suffices for the specifications and reference implementations.

| Command | Scope |
| --- | --- |
| `lake build` | Specifications and theorems imported by `Weblib` |
| `lake test -- spec` | Check [imports and axioms](tools/WeblibAudit.lean) with just the specifications and Lean |
| `lake test -- proofs` | [Axiom audit](tools/AuditAll.lean) including the reference implementations, plus examples |
| `nix run .#coverage > coverage.md` | Save the external comparison report as a Markdown table |
| `lake test -- JsonSchema` | External schema comparisons alone |
| `WEBLIB_SEED=42 lake test -- JsonRpc` | Replay the batch comparison with a chosen seed |
| `lake test` | Proofs and all external comparisons, reporting skipped suites separately |

See the [interop guide](Interop/README.md) for dependencies, datasets and how to read results. On Linux, use `nix develop .#spec` for Lean alone and `nix flake check` for the isolated specification check and all comparisons. The [greeting example](examples/README.md) combines JSON-RPC and JSON Schema.
