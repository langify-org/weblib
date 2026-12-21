# JSON · RFC 8259

[Weblib](../../README.md) · [日本語](README.ja.md) · [Design principles](../principles.md)

**Design proposal.** Weblib has no standalone formalization of RFC 8259 yet. This chapter asks what [JSON-RPC](../jsonrpc/README.md) and [JSON Schema](../jsonschema/README.md) could share.

## A name occurs twice

```json
{"city":"Kyoto","city":"Nara"}
```

The grammar in [§4](https://www.rfc-editor.org/rfc/rfc8259.html#section-4) admits this form. The text recommends unique names and describes readers that reject duplicates or keep the last value. [Section 9](https://www.rfc-editor.org/rfc/rfc8259.html#section-9) also requires parsers to accept texts conforming to the grammar. A model that rejects duplicates should say where it adds that condition. [I-JSON §2.3](https://www.rfc-editor.org/rfc/rfc7493.html#section-2.3) explicitly forbids duplicates.

Starting with a dictionary of unique keys loses the fact that the name occurred twice. This motivates separate questions.

| Clauses | What to specify | Property to investigate |
| --- | --- | --- |
| [§§2–7](https://www.rfc-editor.org/rfc/rfc8259.html#section-2) | Grammar and the content of each production | Having content coincides with grammaticality |
| [§8](https://www.rfc-editor.org/rfc/rfc8259.html#section-8) | UTF-8 bytes, escapes and lone surrogates | Direct and escaped spellings of the same character give the same name |
| [§§4, 6](https://www.rfc-editor.org/rfc/rfc8259.html#section-4) | Choices about repeated names and numeric precision | When does fixing a policy determine a unique value? |
| [§§9–10](https://www.rfc-editor.org/rfc/rfc8259.html#section-9) | Parser and generator contracts with declared limits | Conditions for acceptance, rejection and preservation on round trips |

## Two current starting points

- [`JsonRpc.Spec.request`](../../JsonRpc/Request.lean) examines fields of a `Lean.Json`. It can distinguish an absent ID from an explicit `null`. How a reader parsed the original text lies outside the predicate.
- [`JsonSchema.Value`](../../JsonSchema/Value.lean) uses `Rat` for numbers. Its [equality](../../JsonSchema/Equality.lean) ignores object key order. Lean can also construct a rational such as `1/3` with no finite JSON numeral, or a list of members with repeated keys.

A claim that every value is representable by a JSON document therefore needs a precise domain.

## First milestone

Separate grammatical content, a value under a policy, and schema validity. For instance, distinguish the syntax error in `{"city":}`, rejection of the repeated name above under a uniqueness policy, and the failure of `{"city":""}` under a schema requiring at least one character. Then establish the conditions under which two inputs denoting the same value agree on schema validity.

The [clause map in faenuccio/lean_json_verif](https://github.com/faenuccio/lean_json_verif/blob/b349185dcb35f2e038c7ef6e9539cec9d0be047e/json_spec/RFC8259-COVERAGE.md) helps compare the text with an author's interpretation. [scidonia/jsonspec](https://github.com/scidonia/jsonspec/tree/2215d2120ef8cca18ecfc0ca6ad213f0c0eb6380) gives a different treatment of source positions and resource limits. Both are independent prior work. Weblib currently depends on neither.
