# Weblib

[日本語](README.ja.md) · [Documentation](docs/README.md)

Weblib is a Lean 4 library of mathematical definitions and theorems for Web standards. Our aim is to build a Mathlib for the Web.

## Design

Weblib gives shared concepts a common definition so that proofs carry across standards. JSON Schema and JSON-RPC, for example, both rely on the JSON grammar. The [JSON theory](Spec/JsonText/Uniqueness.lean) proves that a text determines at most one syntax tree. Both standards reuse that result.

[Design principles](docs/principles.md) · [Dependencies between standards](docs/standards/README.md)

## Standards

| Standard | Scope in Lean |
| --- | --- |
| [JSON · RFC 8259](docs/json/README.md) | Text grammar, trees and value interpretation |
| [JSON Schema · 2020-12](docs/jsonschema/README.md) | Document evaluation and value validation |
| [JSON-RPC 2.0](docs/jsonrpc/README.md) | Permitted replies to calls, notifications and batches |
| [JSON Pointer · RFC 6901](docs/standards/addresses.md) | Decoding keys and selecting values |
| [Relative JSON Pointer · draft -01](Spec/JsonPointer/Relative.lean) | Level count and suffix syntax |
| [URI · RFC 3986](docs/standards/addresses.md) | URI and reference syntax, relative resolution |
| [Dates · RFC 3339 §§5.6–5.7](docs/standards/date.md) | Calendar dates and their spelling |
| [UUID · RFC 4122](Spec/Uuid.lean) | Hyphenated hexadecimal spelling |
| [UTF-8 · RFC 3629](docs/standards/addresses.md) | Byte grammar and string encoding |
| [ABNF · RFC 5234 / 7405](docs/standards/abnf.md) | Derivations and, for finitely expandable rules, typed parsers |

<details>
<summary>External comparisons and differential property tests</summary>

Counts show matches over cases compared. Differential property tests use generated inputs with the default seed.

| Standard | Differential PBT | Published cases |
| --- | ---: | ---: |
| [JSON · RFC 8259](docs/json/README.md) | — | 283 / 283 |
| [JSON Schema · 2020-12](docs/jsonschema/README.md) | — | Documents 1,392 / 1,392 |
| [JSON-RPC 2.0](docs/jsonrpc/README.md) | [Sequential store · 48 / 48 batches](Interop/JsonRpc/) | — |
| [JSON Pointer · RFC 6901](docs/standards/addresses.md) | [Decoding · 128 / 128 strings](Interop/JsonPointer/) | Syntax 34 / 34 |
| [Relative JSON Pointer · draft -01](Spec/JsonPointer/Relative.lean) | — | 29 / 29 |
| [URI · RFC 3986](docs/standards/addresses.md) | — | Syntax 72 / 72 |
| [Dates · RFC 3339 §§5.6–5.7](docs/standards/date.md) | — | 76 / 76 |
| [UUID · RFC 4122](Spec/Uuid.lean) | — | 23 / 23 |

[Scope and reproduction](Interop/README.md)

</details>

## Use Weblib in Lean

Add the following dependency to `lakefile.toml` in a Lean 4.37.1 project and run `lake update weblib`.

```toml
[[require]]
name = "weblib"
git = "https://github.com/langify-org/weblib.git"
rev = "2d6223ec7c2b074bba227d643db3ff4f4e435371"
```

Use `import Weblib` for all specifications and theorems, or import an individual subject.

```lean
import JsonText

#check JsonText.Text.unique
```

## Documentation

- [Module and theorem index](docs/README.md)
- [Using JSON Schema with JSON-RPC](examples/README.md)
- [Contributing a specification](CONTRIBUTING.md)
