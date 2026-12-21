# Weblib guide

[Weblib](../README.md) · [日本語](README.ja.md)

New to Lean? Start with [February 29](standards/date.md). The example shows how to read a theorem and how a single date can separate two definitions.

## From a JSON text to an application

1. [JSON](json/README.md) preserves two occurrences of the same key in a syntax tree.
2. [JSON Schema](jsonschema/README.md) separates requiring a field from checking its value.
3. [JSON-RPC](jsonrpc/README.md) distinguishes missing IDs from null IDs when deciding whether to reply.
4. [The greeting server](../examples/README.md) passes validated arguments to a function whose type records the checks.

## Definitions and theorems

Use the module names in the first column with `import`. [`import Weblib`](../Weblib.lean) brings all the specifications into scope.

The table abbreviates namespaces. For instance, inspect the type of `Compliant.silent` in `JsonRpc` as follows.

```lean
import JsonRpc

#check JsonRpc.Compliant.silent
```

| Module | Guide | Definition | Theorem |
| --- | --- | --- | --- |
| `FullDate` | [Dates](standards/date.md) | [`Represents`](../Spec/FullDate.lean) | [`Valid.shape`](../Spec/FullDate.lean) |
| `JsonText` | [JSON](json/README.md) | [`Text`](../Spec/JsonText/Grammar.lean) | [`Text.unique`](../Spec/JsonText/Uniqueness.lean) |
| `JsonSchema` | [Value constraints](jsonschema/README.md) | [`Schema.Satisfies`](../Spec/JsonSchema/Schema.lean) | [`Value.equivalent_iff`](../Spec/JsonSchema/Invariance.lean) |
| `JsonSchema` | [Document evaluation](jsonschema/document.md) | [`Draft202012.Judgment`](../Spec/JsonSchema/Document.lean) | [`Judgment.unique`](../Spec/JsonSchema/Document.lean) |
| `JsonRpc` | [Requests and replies](jsonrpc/README.md) | [`Protocol.Exchange`](../Spec/JsonRpc/Server/Defs.lean) | [`Compliant.silent`](../Spec/JsonRpc/Server/Laws.lean) |
| `JsonPointer` | [Selection](standards/porting.md) | [`Selects`](../Spec/JsonPointer.lean) | [`Selects.unique`](../Spec/JsonPointer.lean) |
| `JsonPointer.Relative` | [Relative pointers](standards/formats.md) | [`Syntax`](../Spec/JsonPointer/Relative.lean) | [`isPointer_iff`](../Spec/JsonPointer/Relative.lean) |
| `Uri` | [Reference resolution](standards/addresses.md) | [`Resolves`](../Spec/Uri.lean) | [`resolve_iff`](../Spec/Uri.lean) |
| `Utf8` | [Byte sequences](standards/addresses.md) | [`Valid`](../Spec/Utf8.lean) | [`validate_iff`](../Spec/Utf8.lean) |
| `Uuid` | [UUID syntax](standards/formats.md) | [`Syntax`](../Spec/Uuid.lean) | [`isUuid_iff`](../Spec/Uuid.lean) |
| `Abnf.Codec` | [Grammar and parsing](standards/abnf.md) | [`Abnf.Derives`](../Spec/Abnf.lean) | [`Codec.parse_iff`](../Spec/Abnf/Codec/Basic.lean) |

## Try the reference implementations

| Guide | import | Implementation theorem |
| --- | --- | --- |
| [JSON parser](json/implementation.md) | `JsonTextLean` | [`parse_exact`](../Impl/JsonTextLean.lean) |
| [JSON Schema validator](jsonschema/implementation.md) | `JsonSchemaLean` | [`validate_conforms`](../Impl/JsonSchemaLean/Correctness.lean) |
| [Sequential JSON-RPC server and migration notes](jsonrpc/implementation.md) | `JsonRpcLean` | [`Server.compliant`](../Impl/JsonRpcLean/Conformance.lean) |

## Check a local checkout

Run these commands at the repository root. The first two need only Lean 4.37.1. The Nix commands target Linux. See [Interop](../Interop/README.md) for external tools and datasets.

| Goal | Command |
| --- | --- |
| Check specifications and theorems | `lake test -- spec` |
| Also check implementations and examples except the optional Mathlib bridge | `lake test -- proofs` |
| Enter a shell for specifications alone | `nix develop .#spec` |
| Save a table of external comparisons | `nix run .#coverage > coverage.md` |
| Run everything from an isolated specification build to interop | `nix flake check` |

## Contribute a specification

- Read the [design and review principles](principles.md) for assumptions and proof scope.
- Identify the relevant [dependencies](standards/README.md) and [editions cited](standards/references.md).
- [Formalize a clause](standards/porting.md) and [choose types from Std or Mathlib](standards/reuse.md).

<details>
<summary>Updating Lean in the development environment</summary>

Update [`lean-toolchain`](../lean-toolchain) and the `lean-nixpkgs` revision in [`flake.nix`](../flake.nix) together. Run `nix flake lock`, enter the new development shell and run `lake clean` once before checking the build.

</details>
