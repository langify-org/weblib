# Dependencies between Web standards

[Documentation](../README.md) · [日本語](README.ja.md) · [Port a clause](porting.md) · [From bytes to a schema location](addresses.md) · [Std and Mathlib](reuse.md) · [Trace a citation](references.md)

Weblib separates concepts that other standards can reuse independently. JSON Pointer syntax, for instance, can be defined without a particular JSON document.

## Definitions and assumptions by subject

| Question | Available definitions and results | Separate obligation |
| --- | --- | --- |
| Which rules does the source define? | [`Source.read_iff`](../../Spec/Abnf/Source.lean) characterizes all readings for a chosen edition. [`compile_iff`](../../Impl/AbnfLean.lean) also covers resolution with initial bindings and core rules | Check the excerpt, indentation, line endings and external bindings |
| What counts as a word? | [`Abnf.Derives`](../../Spec/Abnf.lean) gives finite derivations. [`derives_iff`](../../Spec/Abnf/Witness.lean) relates them to bounded search. After finite expansion [`check_iff`](../../Spec/Abnf/Decision.lean) covers all inputs and [`codec`](../../Spec/Abnf/Codec.lean) derives typed syntax | Check elaborated rules against the original. Failure at a fixed depth cannot establish rejection |
| What do the bytes mean? | [`Wire.valid`](../../Spec/JsonText/Wire.lean) and [`validate_iff`](../../Spec/Utf8.lean) connect JSON, the RFC 3629 grammar and Lean's validator. [`Text`](../../Spec/JsonText/Grammar.lean) preserves duplicates and isolated surrogate escapes in a tree | Relate the existing JSON grammar to a transcription of RFC 8259's ABNF |
| What happens on a redirect? | [HTTP semantics](http.md) resolve a target and preserve the method on 307 and 308. `Http.Redirect.Retains.no_content` covers removal of content fields on a change to retrieval | Classify caller fields, review sensitive information, and regenerate local headers |
| Can two field lines be joined? | [HTTP fields](http.md) preserve names, values, order and section boundaries. `Http.combine_iff` characterizes optional recombination | Supply list definitions, local limits and the receiving policy |
| What if an event stream contains invalid UTF-8? | [`Sse.Wire.decodes`](../../Spec/Sse.lean) relates producer syntax and consumer decoding. [`Sse.chunk_invariant`](../../Impl/SseLean.lean) also holds for malformed input | [The Encoding Standard](sse.md) specifies replacement. The caller supplies the final origin and the closed state at delivery |
| Which resource does a reference identify? | [`Identifies.layout_iff`](../../Spec/JsonSchema/Document/Address.lean) characterizes a schema address by grammatical URI components, resolution and a single decoding pass | The resource must preserve those components when serialized. Choosing a base and providing the index are separate steps |
| Is the selected value unique? | [`JsonPointer.Syntax`](../../Spec/JsonPointer/Grammar.lean), [`Selects.unique` and `selects_append_iff`](../../Spec/JsonPointer.lean). Concatenation composes selections. [`static_pointer`](../../Spec/JsonSchema/Document/References.lean) relates static resolution to direct lookup | Equivalence of indexing and traversal remains open |
| What distinctions disappear at the value level? | [`Model.same_domain`](../../Spec/JsonText/Model.lean) gives agreement on the domain of texts interpreted by Schema and RPC. [`equivalent_iff`](../../Spec/JsonSchema/Invariance.lean) characterizes what normalized schemas can observe | State the [receiver policy](../json/README.md), including the treatment of duplicate names |
| Is a document's verdict unique? | [`Judgment.unique`](../../Spec/JsonSchema/Document.lean) and [`Flag`](../../Spec/JsonSchema/Output.lean). Some references have no finite verdict | [Assumptions](../jsonschema/document.md) include regexes, the remaining formats and available resources |
| Which changes to a reply are permitted? | [JSON-RPC](../jsonrpc/README.md) `TextExchange`, silence on notifications, ID correlation, [permutations](../../Spec/JsonRpc/Batch/Permutation.lean) | Method semantics, transport and scheduling. A [particular method](../../examples/Greeting.lean) may use Schema |

## Rules used in JSON Schema reference resolution

Consider a `$ref` with the value `#/a%7E1b`.

| Question | Rules | Result |
| --- | --- | --- |
| Decode the fragment | [URI, UTF-8](addresses.md) | `/a~1b` |
| Read pointer syntax | [JSON Pointer](porting.md) | One key, `a/b` |
| Select a JSON value | [`JsonPointer.Selects`](../../Spec/JsonPointer.lean) | Requires a document tree |
| Locate a subschema | [JSON Schema Core](../jsonschema/document.md) | Requires a base URI and a resource index |

The first two steps work without the target document. The last two describe different uses of the path. Schema resolution looks up a precomputed index.

## Editions of referenced standards

- **JSON.** [RFC 8259 §§2–8](https://www.rfc-editor.org/rfc/rfc8259.html#section-2) uses ABNF from [5234](https://www.rfc-editor.org/rfc/rfc5234.html) and UTF-8 from [3629 §4](https://www.rfc-editor.org/rfc/rfc3629.html#section-4) for interchange. Distinguish grammar alignment with [ECMA-404](https://ecma-international.org/publications-and-standards/standards/ecma-404/), Unicode ranges and interoperability with IEEE 754. Section 6 does not mandate floating-point rounding.
- **JSON-RPC 2.0.** [Sections 1–2](https://www.jsonrpc.org/specification) cite [RFC 4627 §2](https://www.rfc-editor.org/rfc/rfc4627.html#section-2) and RFC 2119. The older JSON grammar requires an array or object at the top level. Weblib chooses 8259 for input. Consequently `null` parses and yields `-32600` for an invalid request. That choice needs an explicit justification when comparing editions.
- **JSON Schema Draft 2020-12.** [Core §8.2](https://json-schema.org/draft/2020-12/json-schema-core#section-8.2) resolves `$ref` against a base URI to identify a resource and fragment. At the boundary of [RFC 3986 §5](https://www.rfc-editor.org/rfc/rfc3986.html#section-5) and [6901 §6](https://www.rfc-editor.org/rfc/rfc6901.html#section-6), `#/a%7E1b` decodes to `/a~1b` and then to the single key `a/b`. Named anchors have their own resolution. Disabling `format` leaves reference resolution in place.

## Related standards

- The [citation index](references.md) records cited RFCs and drafts. Some cite one another, so Lean imports follow individual definitions.
- The [19 JSON Schema formats](formats.md) each have their own dependencies. A date needs a calendar. The UUID format concerns the structure of a string.

[Validation §8](https://json-schema.org/draft/2020-12/json-schema-validation#section-8) gives annotations for `content*`. Actual decoding would introduce [MIME transfer encodings](https://www.rfc-editor.org/rfc/rfc2045.html), [media types](https://www.rfc-editor.org/rfc/rfc2046.html) and [Base64](https://www.rfc-editor.org/rfc/rfc4648.html). [`+json`](https://www.rfc-editor.org/rfc/rfc6839.html#section-3.1) and [discovering a schema by a link](https://json-schema.org/draft/2020-12/json-schema-core#section-9.5.1.1) can also be studied independently of validity given two documents.
