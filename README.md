# Weblib

**Building a Mathlib for Web standards in Lean 4**

Weblib turns rules from standards such as JSON and JSON-RPC into definitions and theorems you can use to prove properties of your own implementation.

[日本語](README.ja.md) · [Documentation](docs/README.md) · [Design principles](docs/principles.md)

## First example · Leap days

Both strings follow `YYYY-MM-DD`. Only one names a real date.

```lean
import FullDate

#eval FullDate.isValid "2024-02-29"  -- true
#eval FullDate.isValid "2025-02-29"  -- false
```

- `Shape` — The string follows the required spelling
- `Valid` — The date exists on the calendar

[From a check to a proof](docs/standards/date.md) · [Lean definitions](Spec/FullDate.lean)

## Standards and external comparisons

Counts show **matches / cases compared**.

| Standard | Scope in Lean | Differential PBT | Published cases |
| --- | --- | ---: | ---: |
| [JSON · RFC 8259](docs/json/README.md) | Text grammar, trees and value interpretation | — | 283 / 283 |
| [JSON Schema · 2020-12](docs/jsonschema/README.md) | Document evaluation and value validation | — | Documents 1,392 / 1,392 |
| [JSON-RPC 2.0](docs/jsonrpc/README.md) | Permitted replies to calls, notifications and batches | [Sequential store · 48 / 48 batches](Interop/JsonRpc/) | — |
| [JSON Pointer · RFC 6901](docs/standards/addresses.md) | Decoding keys and selecting values | [Decoding · 128 / 128 strings](Interop/JsonPointer/) | 34 / 34 |
| [Relative JSON Pointer · draft -01](Spec/JsonPointer/Relative.lean) | Level count and suffix syntax | — | 29 / 29 |
| [URI · RFC 3986](docs/standards/addresses.md) | URI and reference syntax, relative resolution | — | Syntax 72 / 72 |
| [Dates · RFC 3339](docs/standards/date.md) | Calendar dates and their spelling | — | 76 / 76 |
| [UUID · RFC 4122](Spec/Uuid.lean) | Hyphenated hexadecimal spelling | — | 23 / 23 |
| [UTF-8 · RFC 3629](docs/standards/addresses.md) | Byte grammar and string encoding | — | — |
| [ABNF · RFC 5234](docs/standards/abnf.md) | Productions, derivations, type and parser generation | — | — |

### Reading the table

- **Differential PBT** — One run with the default seed comparing generated inputs against an independent implementation or model
- **Published cases** — Comparisons with fixtures that specify an expected outcome
- **—** — No dedicated comparison of this kind

<details>
<summary>JSON Schema breakdown</summary>

| Subject | Coverage |
| --- | ---: |
| Document evaluation | 1,392 / 1,392 cases |
| Reference CLI | 920 / 1,392 cases |
| `format` names | 6 / 19 formats |
| `format` cases | 234 / 810 cases |

The `format` counts combine the pointer, URI, date and UUID rows.

</details>

[Definitions and proofs](docs/README.md) · [Comparison scope and replay](Interop/README.md)

## Get started

### 1. Add Weblib to a project

Add the following to your Lean 4.37.1 project's `lakefile.toml`.

```toml
[[require]]
name = "weblib"
git = "https://github.com/langify-org/weblib.git"
rev = "2d6223ec7c2b074bba227d643db3ff4f4e435371"
```

### 2. Run the leap day example

Save the example above as `DateExample.lean` and run these commands.

```sh
lake update weblib
lake lean DateExample.lean
```

- `import FullDate` — Load the date specification
- `import Weblib` — Load all specifications

## Contribute

- [Port a standard to Lean](docs/standards/porting.md)
- [Derive a type and parser from a grammar](docs/standards/abnf.md)

| Task in a checkout | Command |
| --- | --- |
| Check specifications and proofs | `lake test -- spec` |
| Show external comparisons | `nix run .#coverage` |
