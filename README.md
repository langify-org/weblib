# Weblib

**English** · [日本語](README.ja.md) · [Design principles](docs/principles.md) · [Map of standards](docs/standards/README.md)

**Weblib is a library of formal specifications and theorems for Web standards in Lean 4.**

When must two implementations of the same standard agree?

For JSON Schema, two validators must agree on whether a given instance satisfies a given normalized schema. Here is the claim in Lean.

```lean
import Weblib
open JsonSchema

example {f g : Schema → Value → Bool}
    (hf : Conforms f) (hg : Conforms g) : f = g :=
  hf.agree hg
```

[`Conforms`](JsonSchema/Conformance.lean) requires a positive answer exactly when [`Satisfies`](JsonSchema/Schema.lean) holds, for every normalized schema and value. This determines the whole Boolean function. Running time and diagnostic messages fall outside its type.

JSON-RPC servers can reply to the same batch in different orders. The [permutation theorem](JsonRpc/Batch/Permutation.lean) shows that the number of replies for each ID is preserved across reorderings.

## Read a standard

| Standard | Question | Current scope |
| --- | --- | --- |
| [HTML](docs/html/README.md) | When is a tag read as text? | Tag spelling, references, coupled tokenization and tree construction, fragments and escaping round trips |
| [UTF-8 · RFC 3629](docs/standards/addresses.md) | Which bytes represent strings? | Agreement of the byte grammar with Lean's UTF-8 validator and encoder |
| [URI · RFC 3986](docs/standards/addresses.md) | Which components determine a reference target? | Generic grammar, strict resolution, dot segments and percent decoding |
| [JSON · RFC 8259](docs/json/README.md) | Which value does a grammatical input denote? | Text grammar, UTF-8 interchange, representability and receiver choices |
| [JSON Pointer · RFC 6901](docs/standards/porting.md) | Which value does a path select? | Grammar, escaping, URI fragments, uniqueness and composition of selection |
| [JSON Schema Draft 2020-12](docs/jsonschema/README.md) | What makes an instance valid? | [Schema documents](docs/jsonschema/document.md), references, evaluated locations and normalized predicates |
| [JSON-RPC 2.0](docs/jsonrpc/README.md) | Which replies may a server send? | Request and response texts, notifications, errors, batches and method contracts |

JSON Schema and JSON-RPC share [one rule for interpreting JSON](JsonText/Model.lean). They can ask different questions about the same input. Neither imports the other.

[From bytes to a schema location](docs/standards/addresses.md) follows the key `京/a` through UTF-8, URI, JSON Pointer and Schema. Each guide connects clauses to public definitions, theorems and open questions. The [design principles](docs/principles.md) explain how to write and review a formalization.

## Port a standard to Lean

The [porting guide](docs/standards/porting.md) reads RFC productions with `abnf%` and proves examples and counterexamples with `by prove_abnf`. For finitely expandable rules, [`Abnf.codec`](Abnf/Codec.lean) derives a syntax type, parser, printer and correctness proofs together. For prose, choose a type from observable inputs and outputs. See [JSON Pointer](examples/JsonPointer.lean) and [JSON-RPC notifications](JsonRpc/Request.lean).

Use the [map of standards](docs/standards/README.md) to identify the next definition, [trace a citation](docs/standards/references.md) to check its edition, and [compare Std and Mathlib](docs/standards/reuse.md) for reusable parts.

## Installation

Add this dependency to a Lean 4.37.1 project's `lakefile.toml` and run `lake update weblib`. Weblib has no external Lean package dependencies.

```toml
[[require]]
name = "weblib"
git = "https://github.com/langify-org/weblib.git"
rev = "f317d6b65302e05e9cd5ee6d3ce2033886a13795"
```

`import Weblib` loads the theories. You can also import `Abnf`, `Utf8`, `Uri`, `JsonText`, `JsonPointer`, `JsonRpc` or `JsonSchema`. Use `Abnf.Notation` for transcription, `Abnf.Witness` for proof search, `Abnf.Decision` for membership and `Abnf.Codec` for typed syntax. When [migrating from jsonrpc](docs/jsonrpc/implementation.md), replace the old dependency and keep the imports.

## Check the proofs

In this repository, `lake build` checks the specifications and theorems. You can also inspect the axioms used by an individual theorem.

```sh
lake build
lake env lean --stdin <<'LEAN'
import Weblib
#print axioms Utf8.validate_iff
#print axioms Uri.resolve_iff
#print axioms JsonSchema.Draft202012.static_pointer
#print axioms Abnf.Codec.parse_iff
#print axioms JsonPointer.Derived.agree
#print axioms JsonPointer.isPointer_iff
#print axioms JsonText.Text.unique
#print axioms JsonText.Model.same_domain
#print axioms JsonSchema.Draft202012.judgment_iff
#print axioms JsonRpc.Protocol.TextExchange.correlated
LEAN
```

Reference implementations of [JSON](docs/json/implementation.md), [JSON-RPC](docs/jsonrpc/implementation.md) and [JSON Schema](docs/jsonschema/implementation.md) are optional. The [greeting example](examples/README.md) combines JSON-RPC and JSON Schema.

Run [`bash tests/check.sh`](tests/check.sh) for both checks.

| Command | What it checks |
| --- | --- |
| `bash tests/check.sh proofs` | Audit dependencies on axioms, check transcriptions and compile examples with Lean alone |
| `bash tests/check.sh e2e 42` | Replay the JSON Pointer and JSON-RPC comparisons with seed 42, check CLI boundaries and run the schema corpus |

External checks use Python 3.10+ and Node.js (tested with 24) and download a [pinned schema corpus](tests/jsonschema/upstream.json) on first use. The [JSONTestSuite comparison](docs/json/implementation.md) runs separately. On Linux you can also run `nix flake check`.
