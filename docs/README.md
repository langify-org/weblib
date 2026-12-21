# Reading Weblib

[Weblib](../README.md) · [日本語](README.ja.md)

## Start with one example

[Leap days](standards/date.md) follows a string from its spelling to a calendar date. It explains the Lean notation and how to run the examples.

| Situation | Chapter | What to look for |
| --- | --- | --- |
| Two keys have the same name | [JSON](json/README.md) | Grammar and the receiver’s policy for constructing values |
| A missing field passes validation | [JSON Schema](jsonschema/README.md) | How `properties` and `required` interact |
| A batch mixes requests and notifications | [JSON-RPC](jsonrpc/README.md) | Which replies are required and what reordering preserves |
| A `$ref` points to a key containing Japanese characters and a slash | [From bytes to a target](standards/addresses.md) | The order of UTF-8, URI and JSON Pointer decoding |
| A handler needs validated arguments | [Greeting server](../examples/README.md) | Passing evidence to a Lean function |

## Find a definition or proof

**Spec** states the rules and theorems. **Impl** chooses an algorithm and shows which rules it meets. **Interop** compares observations with peers or published examples. A dash means there is no separate implementation or comparison. Some definitions, such as the date check, compute directly.

| Standard and guide | Spec | Impl | Interop |
| --- | --- | --- | --- |
| [ABNF · RFC 5234](standards/abnf.md) | [Derivations](../Spec/Abnf.lean) and [typed syntax](../Spec/Abnf/Codec.lean) | — | — |
| [UTF-8 · RFC 3629](standards/addresses.md) | [Byte grammar and Lean encoding](../Spec/Utf8.lean) | — | — |
| [Dates · RFC 3339](standards/date.md) | [Spelling and calendar](../Spec/FullDate.lean) | — | [date](../Interop/JsonSchema/) |
| [UUID · RFC 4122](standards/README.md) | [String representation](../Spec/Uuid.lean) | — | [uuid](../Interop/JsonSchema/) |
| [URI · RFC 3986](standards/addresses.md) | [Reference resolution](../Spec/Uri.lean) | — | — |
| [JSON · RFC 8259](json/README.md) | [Texts and trees](../Spec/JsonText.lean) | [Exact parser](../Impl/JsonTextLean.lean) | [JSONTestSuite](../Interop/JsonText/) |
| [JSON Pointer · RFC 6901](standards/addresses.md) | [Selection](../Spec/JsonPointer.lean) and [decoder agreement](../Spec/JsonPointer/Derived.lean) | — | [Decoded keys](../Interop/JsonPointer/) |
| [Relative JSON Pointer · draft -01](standards/README.md) | [Syntax](../Spec/JsonPointer/Relative.lean) | — | [relative-json-pointer](../Interop/JsonSchema/) |
| [JSON Schema · 2020-12](jsonschema/README.md) | [Documents](../Spec/JsonSchema/Document.lean) and [predicates](../Spec/JsonSchema/Schema.lean) | [Normalized validation](../Impl/JsonSchemaLean/Correctness.lean) | [Upstream fixtures](../Interop/JsonSchema/) |
| [JSON-RPC 2.0](jsonrpc/README.md) | [Permitted replies](../Spec/JsonRpc/Server/Defs.lean) | [Sequential server](../Impl/JsonRpcLean/Conformance.lean) | [Stateful batches](../Interop/JsonRpc/) |

## Run the checks

Run from the repository root. The first two commands need only Lean 4.37.1.

| Goal | Command |
| --- | --- |
| Check specifications and theorems | `lake test -- spec` |
| Include reference implementation proofs and examples | `lake test -- proofs` |
| Enter a shell for specifications alone | `nix develop .#spec` |
| Save a table of external comparisons | `nix run .#coverage > coverage.md` |
| Run everything from an isolated specification build to interop | `nix flake check` |

## Add a standard

1. Look for existing definitions on the [standards map](standards/README.md). [Trace citations](standards/references.md) to check editions.
2. Follow the [porting guide](standards/porting.md) to translate a clause and a pair of distinguishing examples. Check whether [Std or Mathlib](standards/reuse.md) already provides a suitable type.
3. Use the [review principles](principles.md) to match theorem premises to the text. When a peer is available, see [external comparisons](../Interop/README.md).

[Migrating from the jsonrpc package](jsonrpc/implementation.md) preserves existing imports.
