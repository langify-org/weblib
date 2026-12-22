# Weblib

[日本語](README.ja.md) · [Documentation](docs/README.md) · [Apache-2.0](LICENSE)

**A Mathlib for the Web.** *From bytes to browsers.*

Weblib is a Lean 4 library of definitions and theorems for Web standards. Our long-term goal is to formalize every standard that makes the Web work.

<!-- progress:start -->
## Milestones

**13 of 269 documents have an inventory** · 431 requirements · 134 operations

<picture>
  <source media="(max-width: 540px)" srcset="docs/progress/dashboard.compact.svg">
  <img src="docs/progress/dashboard.svg" width="800" alt="Documents started and coverage by document. Expand the tables below for values and links.">
</picture>

Showing the first 12 documents by Spec coverage.

<details>
<summary>Counts and reports by document</summary>

| Document | Spec | Impl | Interop |
| --- | ---: | ---: | ---: |
| [ABNF · RFC 5234](docs/progress/rfc5234.md) | 18/18 (100.0%) | 6/6 (100.0%) | 17/17 (100.0%) |
| [ABNF string literals · RFC 7405](docs/progress/rfc7405.md) | 3/3 (100.0%) | 1/1 (100.0%) | 3/3 (100.0%) |
| [HTML](docs/progress/whatwg-html.md) | ? | ? | ? |
| ↳ [SSE · HTML §§9.2.5–9.2.6](docs/progress/whatwg-html.md#scopes) | 25/25 (100.0%) | 16/16 (100.0%) | 25/25 (100.0%) |
| [JSON · RFC 8259](docs/progress/rfc8259.md) | 16/19 (84.2%) | 2/3 (66.7%) | 0/18 (0.0%) |
| [JSON Pointer · RFC 6901](docs/progress/rfc6901.md) | 9/12 (75.0%) | 5/7 (71.4%) | 3/12 (25.0%) |
| [JSON Schema Core](docs/progress/core.md) | 57/131 (43.5%) | 4/12 (33.3%) | 0/123 (0.0%) |
| [JSON Schema Validation](docs/progress/validation.md) | 45/88 (51.1%) | 8/24 (33.3%) | 0/87 (0.0%) |
| [JSON-RPC](docs/progress/rpc.md) | 18/25 (72.0%) | 9/10 (90.0%) | 9/24 (37.5%) |
| [Relative JSON Pointer](docs/progress/relative.md) | 2/11 (18.2%) | 1/3 (33.3%) | 0/11 (0.0%) |
| [Timestamps · FullDate · RFC 3339](docs/progress/rfc3339.md) | 3/15 (20.0%) | 2/6 (33.3%) | 0/15 (0.0%) |
| [URI · RFC 3986](docs/progress/rfc3986.md) | 53/53 (100.0%) | 34/34 (100.0%) | 53/53 (100.0%) |
| [UTF-8 · RFC 3629](docs/progress/rfc3629.md) | 4/10 (40.0%) | 3/5 (60.0%) | 0/10 (0.0%) |
| [UUID · RFC 4122](docs/progress/rfc4122.md) | 1/21 (4.8%) | 1/7 (14.3%) | 0/21 (0.0%) |

↳ shows a group of sections within a document. A ? marks a scope with unclassified sections.

</details>

<details>
<summary>All 18 collections by stage</summary>

Each document has one current stage and may belong to several collections.

| Collection | Not started | In progress | Formalized | Interop tested | Total |
| --- | ---: | ---: | ---: | ---: | ---: |
| [IETF · Internet Standards (STD)](docs/progress/targets.md#std) | 121 | 2 | 0 | 3 | 126 |
| [IETF · HTTP · httpbis](docs/progress/targets.md#httpbis) | 34 | 0 | 0 | 0 | 34 |
| [IETF · HTTP APIs · httpapi](docs/progress/targets.md#httpapi) | 5 | 0 | 0 | 0 | 5 |
| [IETF · QUIC](docs/progress/targets.md#quic) | 11 | 0 | 0 | 0 | 11 |
| [IETF · CBOR](docs/progress/targets.md#cbor) | 12 | 0 | 0 | 0 | 12 |
| [IETF · JSON · json](docs/progress/targets.md#json) | 2 | 0 | 0 | 0 | 2 |
| [IETF · JSON · jsonbis](docs/progress/targets.md#jsonbis) | 0 | 1 | 0 | 0 | 1 |
| [IETF · JSONPath](docs/progress/targets.md#jsonpath) | 2 | 0 | 0 | 0 | 2 |
| [WHATWG · Living Standards](docs/progress/targets.md#whatwg) | 26 | 1 | 0 | 0 | 27 |
| [W3C · CSS Snapshot 2024 §2.1](docs/progress/targets.md#css) | 24 | 0 | 0 | 0 | 24 |
| [W3C · SVG, WebAssembly, WCAG](docs/progress/targets.md#w3c) | 3 | 0 | 0 | 0 | 3 |
| [Ecma · ECMA-262 & ECMA-402](docs/progress/targets.md#ecma) | 2 | 0 | 0 | 0 | 2 |
| [Unicode 17 · Core](docs/progress/targets.md#unicode) | 1 | 0 | 0 | 0 | 1 |
| [Unicode 17 · Standard Annexes](docs/progress/targets.md#uax) | 15 | 0 | 0 | 0 | 15 |
| [Dates, UUID & pointers](docs/progress/targets.md#formats) | 0 | 4 | 0 | 0 | 4 |
| [JSON Schema 2020-12](docs/progress/targets.md#schema) | 0 | 2 | 0 | 0 | 2 |
| [JSON-RPC 2.0](docs/progress/targets.md#rpc) | 0 | 1 | 0 | 0 | 1 |
| [OpenAPI & GraphQL](docs/progress/targets.md#apis) | 2 | 0 | 0 | 0 | 2 |

</details>

Spec counts fully modeled requirements, Impl counts operations with conformance proofs, and Interop counts requirements exercised by differential property tests. Each denominator comes from the document’s inventory.

[Counting rules](standards/README.md) · [Comparison results and published cases](docs/progress/comparisons.md) · [All targets](docs/progress/targets.md)
<!-- progress:end -->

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
| [URI · RFC 3986](docs/standards/addresses.md) | URI syntax, resolution, normalization and comparison |
| [SSE · HTML §§9.2.5–9.2.6](docs/standards/sse.md) | Incremental decoding, event processing and proof of chunk invariance |
| [Dates · RFC 3339 §§5.6–5.7](docs/standards/date.md) | Calendar dates and their spelling |
| [UUID · RFC 4122](Spec/Uuid.lean) | Hyphenated hexadecimal spelling |
| [UTF-8 · RFC 3629](docs/standards/addresses.md) | Byte grammar and string encoding |
| [ABNF · RFC 5234 / 7405](docs/standards/abnf.md) | Strict rulelists, derivations and typed parsers for finitely expandable rules |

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
- [Dependencies, upstream contributions and trust](policy/README.md)

## License

Weblib's original specifications, proofs, implementations, tools and documentation are licensed under the [Apache License 2.0](LICENSE). Extracted grammars and third-party test data retain their own terms. See the [third-party notices](THIRD_PARTY_NOTICES.md) and the source information in each progress report.
