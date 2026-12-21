# What Weblib formalizes

[Documentation](../README.md) · [日本語](README.ja.md) · [Port a clause](porting.md) · [From bytes to a schema location](addresses.md) · [Std and Mathlib](reuse.md) · [Trace a citation](references.md)

Use this map to find definitions to reuse when adding a standard. For direct links to specific Lean files, see the [subject index](../README.md).

**Does recognizing a JSON Pointer require a JSON parser?** The spelling of `/a~1b` needs only a string and a grammar. Asking what it selects adds a JSON tree. Finding the target of a schema reference adds a base URI and an index of resources.

Work backwards from each question to the **smallest definition it needs**. The [citation map](references.md) separately tracks 222 items including 185 RFCs. Only some of these contribute to any given definition.

## Map of meanings

Read each arrow as inputs on the left and the concept they determine on the right. This describes semantic dependencies. The Lean imports can differ.

```text
terminals + productions           → language
string + escaping                 → path of keys
bytes → string → tokens           → JSON tree
JSON tree + path                  → subtree selection
JSON tree + receiver policy       → value
  value + predicate               → JSON Schema constraint
  constraints + location + scope  → verdict and evaluated locations
  value + method contract         → permitted JSON-RPC replies
```

| Question | Available definitions and results | Separate obligation |
| --- | --- | --- |
| What counts as a word? | [`Abnf.Derives`](../../Spec/Abnf.lean) gives finite derivations. [`derives_iff`](../../Spec/Abnf/Witness.lean) relates them to bounded search. After finite expansion [`check_iff`](../../Spec/Abnf/Decision.lean) covers all inputs and [`codec`](../../Spec/Abnf/Codec.lean) derives typed syntax | Check elaborated rules against the original. Failure at a fixed depth cannot establish rejection |
| What do the bytes mean? | [`Wire.valid`](../../Spec/JsonText/Wire.lean) and [`validate_iff`](../../Spec/Utf8.lean) connect JSON, the RFC 3629 grammar and Lean's validator. [`Text`](../../Spec/JsonText/Grammar.lean) preserves duplicates and isolated surrogate escapes in a tree | Relate the existing JSON grammar to a transcription of RFC 8259's ABNF |
| Does a pointer always select the same location? | [`JsonPointer.Syntax`](../../Spec/JsonPointer/Grammar.lean), [`Selects.unique` and `selects_append_iff`](../../Spec/JsonPointer.lean). Concatenation composes selections. [`static_pointer`](../../Spec/JsonSchema/Document/References.lean) relates static resolution to direct lookup | Equivalence of indexing and traversal remains open |
| What distinctions disappear at the value level? | [`Model.same_domain`](../../Spec/JsonText/Model.lean) gives agreement on the domain of texts interpreted by Schema and RPC. [`equivalent_iff`](../../Spec/JsonSchema/Invariance.lean) characterizes what normalized schemas can observe | State the [receiver policy](../json/README.md), including the treatment of duplicate names |
| Is a document's verdict unique? | [`Judgment.unique`](../../Spec/JsonSchema/Document.lean) and [`Flag`](../../Spec/JsonSchema/Output.lean). Some references have no finite verdict | [Assumptions](../jsonschema/document.md) include regexes, the remaining formats and available resources |
| Which changes to a reply are permitted? | [JSON-RPC](../jsonrpc/README.md) `TextExchange`, silence on notifications, ID correlation, [permutations](../../Spec/JsonRpc/Batch/Permutation.lean) | Method semantics, transport and scheduling. A [particular method](../../examples/Greeting.lean) may use Schema |

## Where the edition matters

- **JSON.** [RFC 8259 §§2–8](https://www.rfc-editor.org/rfc/rfc8259.html#section-2) uses ABNF from [5234](https://www.rfc-editor.org/rfc/rfc5234.html) and UTF-8 from [3629 §4](https://www.rfc-editor.org/rfc/rfc3629.html#section-4) for interchange. Distinguish grammar alignment with [ECMA-404](https://ecma-international.org/publications-and-standards/standards/ecma-404/), Unicode ranges and interoperability with IEEE 754. Section 6 does not mandate floating-point rounding.
- **JSON-RPC 2.0.** [Sections 1–2](https://www.jsonrpc.org/specification) cite [RFC 4627 §2](https://www.rfc-editor.org/rfc/rfc4627.html#section-2) and RFC 2119. The older JSON grammar requires an array or object at the top level. Weblib chooses 8259 for input. Consequently `null` parses and yields `-32600` for an invalid request. That choice needs an explicit justification when comparing editions.
- **JSON Schema Draft 2020-12.** [Core §8.2](https://json-schema.org/draft/2020-12/json-schema-core#section-8.2) resolves `$ref` against a base URI to identify a resource and fragment. At the boundary of [RFC 3986 §5](https://www.rfc-editor.org/rfc/rfc3986.html#section-5) and [6901 §6](https://www.rfc-editor.org/rfc/rfc6901.html#section-6), `#/a%7E1b` decodes to `/a~1b` and then to the single key `a/b`. Named anchors have their own resolution. Disabling `format` leaves reference resolution in place.

## Concepts behind the 19 formats

Compare [Validation §§7.2–7.3](https://json-schema.org/draft/2020-12/json-schema-validation#section-7.2) with [`standardFormats`](../../Spec/JsonSchema/Document/Vocabulary.lean). In the standard dialect `format` is an annotation. For a dialect requiring assertions, distinguish providing checks for all names from proving each check agrees with its specification. **[Six checkers](../../Spec/JsonSchema/Formats.lean)** have proofs of agreement with their Lean definitions on every input.

| Formats | Clauses | Mathematics and boundaries |
| --- | --- | --- |
| `json-pointer` | [6901 §§3–5](https://www.rfc-editor.org/rfc/rfc6901.html#section-3) | Bijection between words and paths. [Checker equivalence](../../Spec/JsonPointer/Grammar.lean) proved for decoded scalar strings. Existence of a target is separate |
| `relative-json-pointer` | [draft -01](https://datatracker.ietf.org/doc/html/draft-handrews-relative-json-pointer-01#section-3) → [6901](https://www.rfc-editor.org/rfc/rfc6901.html) | [Syntax](../../Spec/JsonPointer/Relative.lean) reuses the array index spelling, followed by a pointer or `#`. Evaluation against ancestors is out of scope. |
| `uri`, `uri-reference` | [3986 §§2–5](https://www.rfc-editor.org/rfc/rfc3986.html#section-2) | [Checker equivalence](../../Spec/Uri/Grammar.lean) and [conditions for resolution](../../Spec/Uri.lean) proved. Comparison and normalization are separate questions |
| `iri`, `iri-reference` | [3987 §§2–3](https://www.rfc-editor.org/rfc/rfc3987.html#section-2) → [3986](https://www.rfc-editor.org/rfc/rfc3986.html), [3629](https://www.rfc-editor.org/rfc/rfc3629.html) | Allowed Unicode ranges, mapping to URIs and preconditions for normalization |
| `uri-template` | [6570 §2](https://www.rfc-editor.org/rfc/rfc6570.html#section-2) | Template syntax at all levels. Expansion in a variable environment is a separate problem |
| `uuid` | [4122 §3](https://www.rfc-editor.org/rfc/rfc4122.html#section-3) | [Text layout](../../Spec/Uuid.lean) checks hexadecimal widths and separators, also used in [9562 §4](https://www.rfc-editor.org/rfc/rfc9562.html#section-4). Excludes URNs, version semantics and generation. |
| `date-time`, `date`, `time` | [3339 §§5.6–5.7](https://www.rfc-editor.org/rfc/rfc3339.html#section-5.6), [App. C](https://www.rfc-editor.org/rfc/rfc3339.html#appendix-C) | [`date`](../../Spec/FullDate.lean) combines the grammar with the Std calendar. See the [leap day example](../../examples/Porting/Date.lean). Times, offsets and leap seconds are open. |
| `duration` | [3339 App. A](https://www.rfc-editor.org/rfc/rfc3339.html#appendix-A) | The ISO 8601 production selected by Validation. No conversion of months to a fixed number of seconds |
| `ipv4`, `ipv6` | [2673 §3.2](https://www.rfc-editor.org/rfc/rfc2673.html#section-3.2), [4291 §2.2](https://www.rfc-editor.org/rfc/rfc4291.html#section-2.2) | Four bounded decimal components, zero compression and embedded IPv4. [6891](https://www.rfc-editor.org/rfc/rfc6891.html) obsoletes the cited 2673. Compare its grammar with 3986 before sharing |
| `hostname`, `idn-hostname` | [1123 §2.1](https://www.rfc-editor.org/rfc/rfc1123.html#section-2.1), [5890 §2.3.2.3](https://www.rfc-editor.org/rfc/rfc5890.html#section-2.3.2.3), [5891 §4.4](https://www.rfc-editor.org/rfc/rfc5891.html#section-4.4) | Splitting, lengths and the relation between ASCII and internationalized labels. No DNS lookup |
| `email`, `idn-email` | [5321 §4.1.2](https://www.rfc-editor.org/rfc/rfc5321.html#section-4.1.2), [6531 §3.3](https://www.rfc-editor.org/rfc/rfc6531.html#section-3.3) | SMTP `Mailbox` and its extensions, including quoting, domains and address literals. No deliverability check |
| `regex` | [Validation §§4.3, 7.3.8](https://json-schema.org/draft/2020-12/json-schema-validation#section-7.3.8), [ECMA-262 §21.2](https://262.ecma-international.org/11.0/#sec-patterns) | Distinguish pattern syntax from unanchored `pattern` search. Record required subset and recommended coverage. Backreferences can exceed regular languages |

### Follow the dependencies one level deeper

1. `idn-email` extends earlier rules with `=/` in [6531 §3.3](https://www.rfc-editor.org/rfc/rfc6531.html#section-3.3). The local part needs `atext` from [5322 §3.2.3](https://www.rfc-editor.org/rfc/rfc5322.html#section-3.2.3) and `UTF8-non-ascii` from [6532 §3.1](https://www.rfc-editor.org/rfc/rfc6532.html#section-3.1), which leads back to 3629. Octet rules cannot be applied directly to Unicode characters.
2. On the domain side, trace [U-labels](https://www.rfc-editor.org/rfc/rfc5890.html#section-2.3.2.1), [NFC](https://www.unicode.org/reports/tr15/), [Punycode](https://www.rfc-editor.org/rfc/rfc3492.html), [code point categories and context](https://www.rfc-editor.org/rfc/rfc5892.html) and [bidirectional text](https://www.rfc-editor.org/rfc/rfc5893.html). Specify the Unicode data version and applicable label constraints first. These concepts are shared with `idn-hostname`.
3. Both [Core §15.1](https://json-schema.org/draft/2020-12/json-schema-core#section-15.1) and [Validation §11.1](https://json-schema.org/draft/2020-12/json-schema-validation#section-11.1) name ECMA-262's 11th edition. The latter links to edition 5.1. This survey follows the bibliographic title. Review such choices manually.

### Where to stop

[Validation §8](https://json-schema.org/draft/2020-12/json-schema-validation#section-8) gives annotations for `content*`. Actual decoding would introduce [MIME transfer encodings](https://www.rfc-editor.org/rfc/rfc2045.html), [media types](https://www.rfc-editor.org/rfc/rfc2046.html) and [Base64](https://www.rfc-editor.org/rfc/rfc4648.html). [`+json`](https://www.rfc-editor.org/rfc/rfc6839.html#section-3.1) and [discovering a schema by a link](https://json-schema.org/draft/2020-12/json-schema-core#section-9.5.1.1) can also be studied independently of validity given two documents.

[UTF-8, percent decoding and URI resolution](addresses.md) now feed the default `$ref` lookup. **Suggested next step.** Derive a unique partition into URI components from grammaticality. Calendar dates, UUIDs and IP addresses can exercise the porting method. IDNA and regexes warrant separate studies with explicit editions and coverage.
