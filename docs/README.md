# Weblib documentation

[Weblib](../README.md) · [日本語](README.ja.md) · [Design principles](principles.md) · [Contributing](../CONTRIBUTING.md)

[Selection policy](../policy/scope.md) · [Milestone targets](progress/targets.md) · [How to read coverage](../policy/coverage.md) · [External comparisons](progress/comparisons.md)

[Normative policies](../policy/README.md) · [Lean 4 style](../policy/lean-style.md) · [Dependencies and trust](../policy/trust.md) · [Reuse review](records/reuse.md) · [Upstream candidates](records/upstream.md)

## Guides by standard

- [ABNF](standards/abnf.md) — Reading rulelists, deriving words and building typed parsers
- [URI](standards/addresses.md) — Reference resolution, comparison and application policies
- [HTTP](standards/http.md) — When to combine lines and how to select a handler by Content-Type
- [Server-sent events](standards/sse.md) — Producer grammar, byte chunks and event dispatch
- [JSON](json/README.md) — Grammar, syntax trees and interpretation
- [JSON Schema](jsonschema/README.md) — Constraints on values, [document evaluation](jsonschema/document.md) and [string formats](standards/formats.md)
- [JSON-RPC](jsonrpc/README.md) — Requests, responses, notifications, batches and [method contracts](jsonrpc/design.md)

See [dependencies between standards](standards/README.md) for shared definitions.

## Module and theorem index

The table abbreviates namespaces. Use `#check` to inspect a theorem’s full type.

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
| `Uri` | [Reference resolution](standards/addresses.md) | [`Resolves`](../Spec/Uri/Resolution.lean) | [`resolve_iff`](../Spec/Uri/Resolution.lean) |
| `UriDecide` | [Scheme profiles](standards/addresses.md) | [`Uri.Normalizes`](../Spec/Uri/Normalization.lean) | [`Uri.normalize_iff`](../Decide/UriDecide/Normalization.lean) |
| `Http` | [Field order and selection](standards/http.md) | [`SameFields`](../Spec/Http/Fields.lean) | [`sameFields_iff`](../Spec/Http/Order.lean) |
| `Sse` | [Interpreting event streams](standards/sse.md) | [`Interprets`](../Spec/Sse.lean) | [`read_iff`](../Decide/SseDecide.lean) |
| `Utf8` | [Byte sequences](standards/addresses.md) | [`Valid`](../Spec/Utf8.lean) | [`validate_iff`](../Spec/Utf8.lean) |
| `Uuid` | [UUID syntax](standards/formats.md) | [`Syntax`](../Spec/Uuid.lean) | [`isUuid_iff`](../Spec/Uuid.lean) |
| `Abnf.Source` | [Source syntax](standards/abnf.md) | [`Reads`](../Spec/Abnf/Source/Syntax.lean) | [`read_iff`](../Spec/Abnf/Source.lean) |
| `Abnf.Codec` | [Grammar and parsing](standards/abnf.md) | [`Abnf.Derives`](../Spec/Abnf.lean) | [`Codec.parse_iff`](../Spec/Abnf/Codec/Basic.lean) |

## Examples

- [Forwarding fields](../examples/Http/Proxy.lean) and [dispatching SSE](../examples/Http/Events.lean) using only the specifications
- [First steps in Lean with calendar dates](standards/date.md)
- [Checking JSON-RPC arguments with JSON Schema](../examples/README.md)

## Decision procedures and sample servers

| Guide | import | Equivalence or conformance theorem |
| --- | --- | --- |
| [ABNF compilation](standards/abnf.md) | `AbnfDecide` | [`compile_iff`](../Decide/AbnfDecide.lean) |
| [HTTP Content-Type](standards/http.md) | `HttpDecide` | [`ContentType.present_possible`](../Decide/HttpDecide/ContentType.lean) |
| [JSON parser](json/implementation.md) | `JsonTextDecide` | [`parse_iff`](../Decide/JsonTextDecide.lean) |
| [JSON Schema validator](jsonschema/implementation.md) | `JsonSchemaDecide` | [`validate_iff`](../Decide/JsonSchemaDecide/Correctness.lean) |
| [JSON-RPC codec & sample server](jsonrpc/implementation.md) | `JsonRpcDecide` / `JsonRpcServer` | [`Request.decode_correct`](../Decide/JsonRpcDecide/Codec/Correctness.lean) · [`Server.compliant`](../examples/JsonRpcServer/Conformance.lean) |

[External comparisons](../Interop/README.md) · [Migration from jsonrpc](jsonrpc/migration.md)
