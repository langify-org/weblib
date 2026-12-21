# Weblib

**A library of definitions and theorems for Web standards in Lean 4**

Weblib aims to be a Mathlib for Web standards. Each chapter starts from a published specification and gives precise meanings to its rules.

[日本語](README.ja.md) · [Documentation](docs/README.md) · [Design principles](docs/principles.md)

## When JSON-RPC requires silence

This batch contains two JSON-RPC requests. Only one gets a reply.

```json
[
  {"jsonrpc":"2.0","method":"ping"},
  {"jsonrpc":"2.0","method":"ping","id":null}
]
```

The first request omits `id`, making it a notification. The second supplies `null` as its ID and requires a reply.

The rules for [notifications (§4.1)](https://www.jsonrpc.org/specification#notification) and [batches (§6)](https://www.jsonrpc.org/specification#batch) give a general result. **A server sends no reply exactly when it receives a single notification or a nonempty batch of notifications.**

```lean
import JsonRpc
open JsonRpc

example (h : Protocol.Exchange api input reply) :
    reply = none ↔ Protocol.notificationsOnly input :=
  h.silent
```

[`Exchange`](Spec/JsonRpc/Server/Defs.lean) describes the replies permitted for a given input under a method contract `api`. [The theorem `silent`](Spec/JsonRpc/Server/Laws.lean) derives the exact condition for silence from those rules. An empty batch `[]` requires an error response.

[Explore JSON-RPC](docs/jsonrpc/README.md) · [First steps in Lean](docs/standards/date.md)

## Standards and external comparisons

**Differential property tests (PBT)** compare generated inputs against a second implementation or model. **Published cases** come with expected results. Each count shows matches divided by cases compared.

| Standard | Scope in Lean | Differential PBT | Published cases |
| --- | --- | ---: | ---: |
| [JSON · RFC 8259](docs/json/README.md) | Text grammar, trees and value interpretation | — | 283 / 283 |
| [JSON Schema · 2020-12](docs/jsonschema/README.md) | Document evaluation and value validation | — | Documents 1,392 / 1,392 |
| [JSON-RPC 2.0](docs/jsonrpc/README.md) | Permitted replies to calls, notifications and batches | [Sequential store · 48 / 48 batches](Interop/JsonRpc/) | — |
| [JSON Pointer · RFC 6901](docs/standards/addresses.md) | Decoding keys and selecting values | [Decoding · 128 / 128 strings](Interop/JsonPointer/) | Syntax 34 / 34 |
| [Relative JSON Pointer · draft -01](Spec/JsonPointer/Relative.lean) | Level count and suffix syntax | — | 29 / 29 |
| [URI · RFC 3986](docs/standards/addresses.md) | URI and reference syntax, relative resolution | — | Syntax 72 / 72 |
| [Dates · RFC 3339 §§5.6–5.7](docs/standards/date.md) | Calendar dates and their spelling | — | 76 / 76 |
| [UUID · RFC 4122](Spec/Uuid.lean) | Hyphenated hexadecimal spelling | — | 23 / 23 |
| [UTF-8 · RFC 3629](docs/standards/addresses.md) | Byte grammar and string encoding | — | — |
| [ABNF · RFC 5234 / 7405](docs/standards/abnf.md) | Derivations and, for finitely expandable rules, typed parsers | — | — |

The PBT counts cover one run with the default seed. A dash means there is no dedicated comparison. The counts describe the sample only.

<details>
<summary>Why the JSON Schema evaluator and CLI cover different cases</summary>

[Document evaluation](docs/jsonschema/document.md) handles references and matched all 1,392 selected cases. The [reference CLI](docs/jsonschema/implementation.md) translates a subset to reference-free conditions. It matched 920 cases and reported 472 as unsupported.

A separate suite covers 19 [`format` names](docs/standards/formats.md). The two pointer formats, the two URI formats, dates and UUIDs account for 234 matches across six formats. The remaining 576 cases are unsupported.

</details>

[Reproduce the comparisons](Interop/README.md)

## Use Weblib in Lean

Add this dependency to `lakefile.toml` in a Lean 4.37.1 project.

```toml
[[require]]
name = "weblib"
git = "https://github.com/langify-org/weblib.git"
rev = "2d6223ec7c2b074bba227d643db3ff4f4e435371"
```

Save the Lean code above as `RpcExample.lean`. A successful proof produces no output from `example`.

```sh
lake update weblib
lake lean RpcExample.lean
```

Import individual subjects with `import FullDate` or `import JsonRpc`. Use `import Weblib` for the full collection of specifications and theorems. Reference implementations have separate imports.

## Explore the library

- [Find definitions and theorems by subject](docs/README.md)
- [Combine JSON Schema and JSON-RPC](examples/README.md)
- [Formalize a clause in Lean](docs/standards/porting.md)
