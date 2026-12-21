# JSON Schema Draft 2020-12

[Documentation](../README.md) · [日本語](README.ja.md) · [Design principles](../principles.md) · [Document evaluation](document.md) · [Reference implementation](implementation.md)

JSON Schema expresses constraints on JSON values using JSON itself. A requirement as simple as “the object must have a string field called `city`” combines three separate rules.

## Presence and type

```json
{
  "type": "object",
  "required": ["city"],
  "properties": {"city": {"type": "string"}}
}
```

| Instance | Verdict | Reason |
| --- | --- | --- |
| `{"city":"京都"}` | Valid | All three conditions hold |
| `{}` | Invalid | `required` demands the field |
| `{"city":5}` | Invalid | The `type` inside `properties` requires a string |
| `0` | Invalid | The outer `type` requires an object |

In [Core §10.3.2.1](https://json-schema.org/draft/2020-12/json-schema-core#section-10.3.2.1), `properties` constrains only names shared by the schema and the instance. The separate `required` assertion in [Validation §6.5.3](https://json-schema.org/draft/2020-12/json-schema-validation#section-6.5.3) demands presence. Both apply only to objects, so requiring an object also takes a `type` assertion.

Isolate the `properties` rule. The empty object satisfies it for **every** condition `s` on `city`.

```lean
import JsonSchema
open JsonSchema

example (s : Schema) : (Schema.property "city" s).Satisfies (.obj []) := by
  simp [Schema.Satisfies]
```

Here `.obj []` is the empty object. The theorem still holds if `s` rejects every value.

## Documents and values

- **Evaluate a document.** [`Draft202012.Judgment`](document.md) relates two texts, a schema and an instance, to an outcome. References and evaluated locations matter. A verdict may be absent.
- **Constrain a Lean value.** [`Schema.Satisfies`](../../Spec/JsonSchema/Schema.lean) relates a normalized, reference-free condition to a value. Each such condition has a verdict on every value.

| Source | Definition | Question |
| --- | --- | --- |
| [Core §4.2](https://json-schema.org/draft/2020-12/json-schema-core#section-4.2) | [`Value`](../../Spec/JsonSchema/Value.lean) and [`Equivalent`](../../Spec/JsonSchema/Equality.lean) | When are two values equal? |
| [Validation §6](https://json-schema.org/draft/2020-12/json-schema-validation#section-6) | [`Assertion.Holds`](../../Spec/JsonSchema/Assertion.lean) | Which conditions can a single value satisfy? |
| [Core §10](https://json-schema.org/draft/2020-12/json-schema-core#section-10) | [`Schema.Satisfies`](../../Spec/JsonSchema/Schema.lean) | Which conditions apply to which children, and how do their results combine? |

`Schema` represents normalized conditions. For example, `.allOf []` expresses a condition every value satisfies. In a document, [§10.2.1.1](https://json-schema.org/draft/2020-12/json-schema-core#section-10.2.1.1) requires a nonempty array for `allOf`. The type `s.Valid` is `{v : Value // s.Satisfies v}`. Whether the schema document itself is valid is a separate question.

`Value` uses `Rat` for numbers, so it can express `1/3` even though no finite JSON numeral denotes it. Objects are lists of fields. Relating these to the JSON Schema data model assumes unique names. The [JSON chapter](../json/README.md) derives the conditions under which text denotes an instance.

## Read the city from a validated profile

```lean
import JsonSchema
open JsonSchema

def cityName : Schema := .allOf [.assertion (.type .string), .assertion (.minLength 1)]
def address := Schema.requiredObject [("city", cityName)]
def profile := Schema.requiredObject [("address", address)]

def city (v : profile.Valid) : cityName.Valid :=
  let a := v.field "address" address (by simp)
  a.field "city" cityName (by simp)
```

[`requiredObject`](../../Spec/JsonSchema/Object.lean) requires every listed field and allows extra properties by default. This Lean function combines `type`, `required`, `properties`, and `additionalProperties` using the existing vocabulary.

`field` uses the guarantee that the member exists and satisfies its declared subschema. Each `by simp` establishes only membership in the declaration list. Once a profile is checked, reading its address and city needs no further validation. The theorem `lookup_field` ties the returned value to the original instance.

## When no normalized schema can tell two values apart

```lean
import JsonSchema
open JsonSchema

example (v w : Value) :
    v.Equivalent w ↔ ∀ s : Schema, s.Satisfies v ↔ s.Satisfies w :=
  Value.equivalent_iff
```

[This theorem](../../Spec/JsonSchema/Invariance.lean) characterizes equality by what schemas can observe. In the forward direction, sorting object keys at any depth preserves every condition. For the converse, the single schema `const w` suffices. It accepts `w`, so if it also accepts `v`, the two values are equal.

This extends to texts. For example, `1` and `1.0` denote the same number. [`acceptsText_iff_const`](../../Spec/JsonSchema/FromText.lean) shows that whenever a normalized schema distinguishes two texts, a single `const` test suffices.

## What a validator must prove

[`Conforms`](../../Spec/JsonSchema/Conformance.lean) requires `test s v = true ↔ s.Satisfies v` for every `s` and `v`. Then `Conforms.agree` gives equality of any two such functions, and `Conforms.congr` gives equal answers on equivalent values.

The [reference implementation](implementation.md) proves this contract in [`validate_conforms`](../../Impl/JsonSchemaLean/Correctness.lean). An [exact parser](../json/implementation.md) can supply instances under an explicit policy. Its proof does not cover the CLI’s `Lean.Json.parse` or schema document normalization. The implementation guide lists supported keywords and external checks.

## What normalization must preserve

[Document evaluation](document.md) tracks reference targets and locations covered by successful branches. [`Normalizes`](../../Spec/JsonSchema/Document.lean) states the obligation for replacing a document with a `Schema`. Every input value must have a verdict, and acceptance must agree in both directions. `Normalizes.correct` lifts that proof to texts.

For example, in the [local reference example](../../examples/JsonSchema/References.lean), the document `{"$ref":"#"}` has no finite verdict on any input. Replacing it with a `Schema` that always decides would lose that distinction.
