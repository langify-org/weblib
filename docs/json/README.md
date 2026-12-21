# JSON · RFC 8259

[Documentation](../README.md) · [日本語](README.ja.md) · [Source](https://www.rfc-editor.org/rfc/rfc8259.html) · [Reference parser](implementation.md)

Reading this object straight into a dictionary can lose one of the two city names.

```json
{"city":"京都","\u0063ity":"奈良"}
```

The text follows the grammar in [RFC 8259 §4](https://www.rfc-editor.org/rfc/rfc8259.html#section-4). Yet `\u0063` denotes `c`, so the name occurs twice. RFC 8259 recommends unique names. [I-JSON §2.3](https://www.rfc-editor.org/rfc/rfc7493.html#section-2.3) requires them.

Weblib separates three steps.

| Step | Result for this text |
| --- | --- |
| [`JsonText.Text`](../../Spec/JsonText/Grammar.lean) | The tree retains both occurrences of `city` in source order |
| [`JsonSchema.InstanceOf`](../../Spec/JsonSchema/FromText.lean) | Weblib’s receiver policy gives a tree with duplicate names no instance value |
| [`Schema.Satisfies`](../../Spec/JsonSchema/Schema.lean) | There is no instance on which to check a city constraint |

## When a tree denotes a value

For the [JSON Schema data model](https://json-schema.org/draft/2020-12/json-schema-core#section-4.2.1), Weblib rejects repeated names and interprets decimals as exact rationals. With this policy, two conditions characterize success at every depth.

- [`UniqueNames`](../../Spec/JsonText/Interoperability.lean) requires distinct names in every object after unescaping.
- `ScalarStrings` requires a sequence of Unicode scalar values for every name and string. For example, `"\uDEAD"` satisfies the grammar but fails this condition.

```lean
import JsonSchema.FromText

example (h : JsonText.Text s tree) :
    (∃ v, JsonSchema.InstanceOf s v) ↔ tree.UniqueNames ∧ tree.ScalarStrings :=
  JsonSchema.instance_iff h
```

The [city proofs](../../examples/Json/City.lean) distinguish three judgments using the same field.

| Text | Grammatical | Denotes an instance under this policy | Nonempty city constraint |
| --- | --- | --- | --- |
| `{"city":}` | No | — | — |
| Opening example | Yes | No | — |
| `{"city":""}` | Yes | Yes | Fails |

## A receiver policy shared by JSON Schema and JSON-RPC

The JSON Schema model uses rational numbers and the JSON-RPC model uses `Lean.JsonNumber`. Both adopt the same rules for names and strings from [`JsonText.Model`](../../Spec/JsonText/Model.lean). They obtain values from exactly the same texts.

```lean
import Weblib

example (s : String) :
    (∃ v, JsonSchema.InstanceOf s v) ↔ ∃ j, JsonRpc.model.Denotes s j :=
  JsonSchema.model.same_domain JsonRpc.model
```

The theorem compares **whether a text denotes a value**. Satisfying a schema and forming a valid RPC request are further conditions.

## Which changes in spelling matter?

`[1,"𝄞"]` and `[ 1.0e+0, "\uD834\uDD1E" ]` differ in decimal notation, whitespace and the spelling of a non-BMP character. Every normalized, reference-free schema gives the same answer on both texts. The [proof](../../examples/Json/Equality.lean) uses this general theorem.

```lean
import JsonSchema.FromText
open JsonSchema

example (a : InstanceOf s v) (b : InstanceOf t w) :
    v.Equivalent w ↔ ∀ schema : Schema, schema.AcceptsText s ↔ schema.AcceptsText t :=
  a.equivalent_iff b
```

[One direction](../../Spec/JsonSchema/FromText.lean) gives invariance under instance equality. Conversely, `const` can distinguish any two inequivalent values. Both inputs must denote instances.

## Which values have a text?

[`representable`](../../Spec/JsonText/Representation.lean) gives every grammar tree a text, including repeated names and isolated surrogate escapes. `encoder_exists` uses classical choice. The theorem promises existence without prescribing a rendering algorithm.

After interpretation, the answer depends on the target value. [`number_instance_iff`](../../Spec/JsonSchema/FromText.lean) says exactly which rationals have a JSON spelling. They are the numbers `m / 10^k` for an integer `m` and a natural number `k`. For example, `1/8` has a spelling and `1/3` has none.

## Read by clause

| [RFC 8259](https://www.rfc-editor.org/rfc/rfc8259.html) | What to inspect |
| --- | --- |
| [§§2–3](https://www.rfc-editor.org/rfc/rfc8259.html#section-2) | [`Token.next`](../../Spec/JsonText/Token.lean) recognizes four whitespace characters. [`Text`](../../Spec/JsonText/Grammar.lean) requires a single value consuming the whole input, including top-level scalars |
| [§§4–5](https://www.rfc-editor.org/rfc/rfc8259.html#section-4) | `Reads`, `Members` and `Elements` describe objects and arrays. [`Text.unique`](../../Spec/JsonText/Uniqueness.lean) proves that a text determines its tree |
| [§6](https://www.rfc-editor.org/rfc/rfc8259.html#section-6) | [`Number.read`](../../Spec/JsonText/Number.lean) retains a sign, coefficient and decimal exponent. `exactValue` expands the number later |
| [§§7–8](https://www.rfc-editor.org/rfc/rfc8259.html#section-7) | [`Units.decode_iff`](../../Spec/JsonText/Unicode.lean) relates decodable UTF-16 sequences to strings. [`Wire`](../../Spec/JsonText/Wire.lean) specifies UTF-8 interchange. `WithBOM` describes a receiver concession for a leading BOM |
| [§§9–10](https://www.rfc-editor.org/rfc/rfc8259.html#section-9) | [`AcceptsWithin` and `Generates`](../../Spec/JsonText/Conformance.lean) cover acceptance within declared limits and grammatical output. Round trips require stronger contracts, `ExactParser` without limits or extensions and `Encodes` for preservation of meaning |

## Review boundary and prior work

Humans must compare the Lean definitions to the published ABNF. In particular, the lexical rules are functions shared with the [reference parser](implementation.md). [The UTF-8 chapter](../standards/addresses.md) proves equivalence of the RFC 3629 byte grammar with Lean's encoder and validator. Reviewers must also assess whether a proposed domain for `AcceptsWithin` describes permitted limits. Full I-JSON, media type registration and resource guarantees are outside this chapter.

The [schema and instance](../jsonschema/document.md) and [RPC input and reply](../jsonrpc/README.md) all use this grammar. The `validate` and `store` commands use `Lean.Json.parse`. Its agreement with the grammar and the correctness of schema normalization remain open.

The [clause map in faenuccio/lean_json_verif](https://github.com/faenuccio/lean_json_verif/blob/b349185dcb35f2e038c7ef6e9539cec9d0be047e/json_spec/RFC8259-COVERAGE.md) helps compare the text with an author's interpretation. [scidonia/jsonspec](https://github.com/scidonia/jsonspec/tree/2215d2120ef8cca18ecfc0ca6ad213f0c0eb6380) gives a different treatment of source positions and resource limits. Both are independent prior work. Weblib currently depends on neither.
