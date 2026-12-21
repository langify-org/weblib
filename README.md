# Weblib

**English** · [日本語](README.ja.md) · [Documentation](docs/README.md) · [Design principles](docs/principles.md)

**Weblib is a Lean 4 library of rules from Web standards including JSON, JSON Schema and JSON-RPC.** Try a concrete example alongside the original text, or use the definitions to prove a property of your own implementation.

## An example with dates

Both `2024-02-29` and `2025-02-29` have the right number of digits for a year, month and day. Only 2024 was a leap year.

```lean
import FullDate

#eval FullDate.isValid "2024-02-29"  -- true
#eval FullDate.isValid "2025-02-29"  -- false
```

Weblib calls the spelling rule `Shape` and the calendar condition `Valid`. [Leap days](docs/standards/date.md) explains how to read these results and prove that every valid date has the required shape.

## Standards and external comparisons

Follow a standard to explore its definitions. **Differential property-based testing (PBT)** compares results on generated inputs with another implementation or model. The last two columns show matches out of cases compared. A dash means there is no dedicated check of that kind.

| Standard | Scope in Lean | Differential PBT | Published cases |
| --- | --- | --- | --- |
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

**Reading the counts.** PBT shows one run with the default seed. JSON counts cases with a required outcome. The reference CLI handles 920 of the 1,392 JSON Schema document cases. The separate `format` checks across the pointer, URI, date and UUID rows cover **6 of 19 formats and 234 of 810 cases**. These counts do not measure the percentage of a standard formalized.

[Definitions, proofs and implementations](docs/README.md) · [Comparison scope and replay](Interop/README.md) · Run `nix run .#coverage` from a checkout to see local results.

## Get started

In a Lean 4.37.1 project, add this dependency to `lakefile.toml` and run `lake update weblib`.

```toml
[[require]]
name = "weblib"
git = "https://github.com/langify-org/weblib.git"
rev = "2d6223ec7c2b074bba227d643db3ff4f4e435371"
```

Save the example above as `DateExample.lean` and run `lake lean DateExample.lean`. Use `import Weblib` for all specifications or import an individual subject such as `FullDate`. There are no external Lean package dependencies.

From a checkout, run `lake test -- spec` to check the specifications and proofs. See [porting a standard](docs/standards/porting.md) and [running external comparisons](Interop/README.md).
