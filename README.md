# Weblib

**English** · [日本語](README.ja.md) · [Design principles](docs/principles.md)

**Weblib is a library of formal specifications and theorems for Web standards in Lean 4.**

When must two implementations of the same standard agree?

For JSON Schema, two validators must agree on whether a given instance satisfies a given schema. Here is that claim for the fragment formalized in Weblib.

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
| [JSON · RFC 8259](docs/json/README.md) | Which value does a grammatical input denote? | Text grammar, UTF-8 interchange, receiver choices and parser contracts |
| [JSON-RPC 2.0](docs/jsonrpc/README.md) | Which replies may a server send? | Parsed inputs, notifications, errors, batches and method contracts |
| [JSON Schema Draft 2020-12](docs/jsonschema/README.md) | Can a schema distinguish two values? | Normalized schemas and values in a reference-free fragment |

Each guide connects clauses to public definitions, theorems and open questions. The [design principles](docs/principles.md) explain how to write and review a formalization.

## Installation

Add this dependency to a Lean 4.37.1 project's `lakefile.toml` and run `lake update weblib`. Weblib has no external Lean package dependencies.

```toml
[[require]]
name = "weblib"
git = "https://github.com/langify-org/weblib.git"
rev = "50cc4d3ab6a83c35c05e3c2d770e4f7497d02323"
```

`import Weblib` loads all three theories and [the connection from JSON text to schema instances](JsonSchema/FromText.lean). Each theory also stands alone as `JsonText`, `JsonRpc` or `JsonSchema`. When [migrating from jsonrpc](docs/jsonrpc/implementation.md), replace the old dependency and keep the imports.

## Check the proofs

In this repository, `lake build` checks the specifications and theorems. You can also inspect the axioms used by an individual theorem.

```sh
lake build
lake env lean --stdin <<'LEAN'
import Weblib
#print axioms JsonText.Text.unique
#print axioms JsonSchema.instance_iff
#print axioms JsonSchema.Conforms.agree
#print axioms JsonRpc.Compliant.silent
LEAN
```

Reference implementations of [JSON](docs/json/implementation.md), [JSON-RPC](docs/jsonrpc/implementation.md) and [JSON Schema](docs/jsonschema/implementation.md) are optional. The [greeting example](examples/README.md) combines JSON-RPC and JSON Schema. Run [`bash tests/check.sh`](tests/check.sh) for the proof audit, examples and external comparisons. The [JSONTestSuite comparison](docs/json/implementation.md) runs separately. It uses Python 3.10 or later and downloads a [pinned corpus](tests/jsonschema/upstream.json) on the first run. On Linux you can also run `nix flake check`.
