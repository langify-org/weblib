# The 19 JSON Schema formats

[Dependencies](README.md) · [Document evaluation](../jsonschema/document.md) · [日本語](formats.ja.md)

Consider `"2025-02-29"` against `{"type":"string","format":"date"}`. It passes in the standard dialect because it is a string and `format` is an annotation. A dialect enforcing formats with [Weblib’s date rule](date.md) rejects the same value because the day does not exist.

## Providing a check and proving its meaning

Weblib separates the obligations in [Validation §§7.2–7.3](https://json-schema.org/draft/2020-12/json-schema-validation#section-7.2).

- [`Formats`](../../Spec/JsonSchema/Document/Vocabulary.lean) — A checker exists for every standard name. Every recognized format rejects at least one string
- [`Formats.Implements`](../../Spec/JsonSchema/Document/Vocabulary.lean) — For one name, the checker agrees with its stated meaning on every string

A provider that always rejects every string for every name could meet the first condition. The second condition requires a separate definition of each format.

## Six checkers with proofs of agreement

Each entry in [`provedFormats`](../../Spec/JsonSchema/Formats.lean) packages a name, a predicate, a checker and an equivalence proof. Given the corresponding lookup equation, `StringFormat.implements` establishes `Formats.Implements`.

| Formats | Clauses | Mathematics and boundaries |
| --- | --- | --- |
| `json-pointer` | [6901 §§3–5](https://www.rfc-editor.org/rfc/rfc6901.html#section-3) | [Checker equivalence](../../Spec/JsonPointer/Grammar.lean) proved for decoded scalar strings. Existence of a target is separate |
| `relative-json-pointer` | [draft -01](https://datatracker.ietf.org/doc/html/draft-handrews-relative-json-pointer-01#section-3) → [6901](https://www.rfc-editor.org/rfc/rfc6901.html) | [Syntax](../../Spec/JsonPointer/Relative.lean) reuses the array index spelling, followed by a pointer or `#`. Evaluation against ancestors is out of scope. |
| `uri`, `uri-reference` | [3986 §§2–5](https://www.rfc-editor.org/rfc/rfc3986.html#section-2) | [Checker equivalence](../../Spec/Uri/Grammar.lean) and [conditions for resolution](../../Spec/Uri/Resolution.lean) proved. [Comparison and normalization](../../Spec/Uri/Comparison.lean) go beyond format checking |
| `uuid` | [4122 §3](https://www.rfc-editor.org/rfc/rfc4122.html#section-3) | [Text layout](../../Spec/Uuid.lean) checks hexadecimal widths and separators, also used in [9562 §4](https://www.rfc-editor.org/rfc/rfc9562.html#section-4). Excludes URNs, version semantics and generation. |
| `date` | [3339 §§5.6–5.7](https://www.rfc-editor.org/rfc/rfc3339.html#section-5.6), [App. C](https://www.rfc-editor.org/rfc/rfc3339.html#appendix-C) | [`date`](../../Spec/FullDate.lean) combines the grammar with the Std calendar. See the [leap day example](../../examples/Porting/Date.lean). Times, offsets and leap seconds are open. |

The [234 published cases](../../Interop/README.md) for these names exercise the six checkers directly. Weblib has no complete provider for all 19 formats yet.

## Dependencies for the remaining 13 names

| Formats | Clauses | Mathematics and boundaries |
| --- | --- | --- |
| `iri`, `iri-reference` | [3987 §§2–3](https://www.rfc-editor.org/rfc/rfc3987.html#section-2) → [3986](https://www.rfc-editor.org/rfc/rfc3986.html), [3629](https://www.rfc-editor.org/rfc/rfc3629.html) | Allowed Unicode ranges, mapping to URIs and preconditions for normalization |
| `uri-template` | [6570 §2](https://www.rfc-editor.org/rfc/rfc6570.html#section-2) | Template syntax at all levels. Expansion in a variable environment is a separate problem |
| `date-time`, `time` | [3339 §§5.6–5.7](https://www.rfc-editor.org/rfc/rfc3339.html#section-5.6), [App. C](https://www.rfc-editor.org/rfc/rfc3339.html#appendix-C) | Time of day, offsets and leap seconds. Combine these with a calendar date for `date-time` |
| `duration` | [3339 App. A](https://www.rfc-editor.org/rfc/rfc3339.html#appendix-A) | The ISO 8601 production selected by Validation. No conversion of months to a fixed number of seconds |
| `ipv4`, `ipv6` | [2673 §3.2](https://www.rfc-editor.org/rfc/rfc2673.html#section-3.2), [4291 §2.2](https://www.rfc-editor.org/rfc/rfc4291.html#section-2.2) | Four bounded decimal components, zero compression and embedded IPv4. [6891](https://www.rfc-editor.org/rfc/rfc6891.html) obsoletes the cited 2673. Compare its grammar with 3986 before sharing |
| `hostname`, `idn-hostname` | [1123 §2.1](https://www.rfc-editor.org/rfc/rfc1123.html#page-13), [5890 §2.3.2.3](https://www.rfc-editor.org/rfc/rfc5890.html#section-2.3.2.3), [5891 §4.4](https://www.rfc-editor.org/rfc/rfc5891.html#section-4.4) | Splitting, lengths and the relation between ASCII and internationalized labels. No DNS lookup |
| `email`, `idn-email` | [5321 §4.1.2](https://www.rfc-editor.org/rfc/rfc5321.html#section-4.1.2), [6531 §3.3](https://www.rfc-editor.org/rfc/rfc6531.html#section-3.3) | SMTP `Mailbox` and its extensions, including quoting, domains and address literals. No deliverability check |
| `regex` | [Validation §§4.3, 7.3.8](https://json-schema.org/draft/2020-12/json-schema-validation#section-7.3.8), [ECMA-262 §21.2](https://262.ecma-international.org/11.0/#sec-patterns) | Distinguish pattern syntax from unanchored `pattern` search. Backreferences can exceed regular languages |

### Internationalized mail and the regex edition

1. `idn-email` extends earlier rules with `=/` in [6531 §3.3](https://www.rfc-editor.org/rfc/rfc6531.html#section-3.3). The local part needs `atext` from [5322 §3.2.3](https://www.rfc-editor.org/rfc/rfc5322.html#section-3.2.3) and `UTF8-non-ascii` from [6532 §3.1](https://www.rfc-editor.org/rfc/rfc6532.html#section-3.1), which leads back to 3629. Octet rules cannot be applied directly to Unicode characters.
2. On the domain side, trace [U-labels](https://www.rfc-editor.org/rfc/rfc5890.html#section-2.3.2.1), [NFC](https://www.unicode.org/reports/tr15/), [Punycode](https://www.rfc-editor.org/rfc/rfc3492.html), [code point categories and context](https://www.rfc-editor.org/rfc/rfc5892.html) and [bidirectional text](https://www.rfc-editor.org/rfc/rfc5893.html). Specify the Unicode data version and applicable label constraints first. These concepts are shared with `idn-hostname`.
3. Both [Core §15.1](https://json-schema.org/draft/2020-12/json-schema-core#section-15.1) and [Validation §11.1](https://json-schema.org/draft/2020-12/json-schema-validation#section-11.1) name ECMA-262's 11th edition. The latter links to edition 5.1. This survey follows the bibliographic title. Review such choices manually.
