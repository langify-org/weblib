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
| [JSON · RFC 8259](docs/json/README.md) | Which value does a grammatical input denote? | Design and prior work. A standalone formalization is planned |
| [JSON-RPC 2.0](docs/jsonrpc/README.md) | Which replies may a server send? | Parsed inputs, notifications, errors, batches and method contracts |
| [JSON Schema Draft 2020-12](docs/jsonschema/README.md) | Can a schema distinguish two values? | Normalized schemas and values in a reference-free fragment |

Each guide connects clauses to public definitions, theorems and open questions. The [design principles](docs/principles.md) explain how to write and review a formalization.

## Installation

Add this dependency to a Lean 4.37.1 project's `lakefile.toml` and run `lake update weblib`. Weblib has no external Lean package dependencies.

```toml
[[require]]
name = "weblib"
git = "https://github.com/langify-org/weblib.git"
rev = "c08e5e5c21cfe00fc1316d2054fafcacc556f9e7"
```

`import Weblib` loads both theories. Use `import JsonRpc` or `import JsonSchema` independently. When [migrating from jsonrpc](docs/jsonrpc/implementation.md), replace the old dependency and keep the imports.

## Check the proofs

In this repository, `lake build` checks the specifications and theorems. You can also inspect the axioms used by an individual theorem.

```sh
lake build
lake env lean --stdin <<'LEAN'
import Weblib
#print axioms JsonSchema.Conforms.agree
#print axioms JsonRpc.Compliant.silent
LEAN
```

Reference implementations of [JSON-RPC](docs/jsonrpc/implementation.md) and [JSON Schema](docs/jsonschema/implementation.md) are optional. The [greeting example](examples/README.md) combines both standards. Run [`bash tests/check.sh`](tests/check.sh) for the full checks including conformance proofs and external comparisons. It uses Python 3.10 or later and downloads a [pinned corpus](tests/jsonschema/upstream.json) on the first run. On Linux you can also run `nix flake check`.
