# JSON Schema Draft 2020-12

[Weblib](../../README.md) · [日本語](README.ja.md) · [Design principles](../principles.md)

**Fix a schema and you have a predicate on JSON values.** [Core](https://json-schema.org/draft/2020-12/json-schema-core) defines the data model and how schemas apply. [Validation](https://json-schema.org/draft/2020-12/json-schema-validation) defines assertions such as type and length. Weblib formalizes a reference-free fragment of these specifications.

## Why does the empty object pass?

Consider `{"properties":{"city":false}}`. If `city` occurs, every value for it fails. Yet `{}` passes. In fact, replace `false` with **any schema** and the empty object still passes.

```lean
import JsonSchema
open JsonSchema

example (s : Schema) : (Schema.property "city" s).Satisfies (.obj []) := by
  simp [Schema.Satisfies]
```

In [Core §10.3.2.1](https://json-schema.org/draft/2020-12/json-schema-core#section-10.3.2.1), `properties` constrains only names shared by the schema and the instance. The separate `required` assertion in [Validation §6.5.3](https://json-schema.org/draft/2020-12/json-schema-validation#section-6.5.3) demands presence. Both apply only to objects, so requiring an object also takes a `type` assertion.

## Read by clause

| Source | Definition | Question |
| --- | --- | --- |
| [Core §4.2](https://json-schema.org/draft/2020-12/json-schema-core#section-4.2) | [`Value`](../../JsonSchema/Value.lean) and [`Equivalent`](../../JsonSchema/Equality.lean) | When are two values equal? |
| [Validation §6](https://json-schema.org/draft/2020-12/json-schema-validation#section-6) | [`Assertion.Holds`](../../JsonSchema/Assertion.lean) | Which conditions can a single value satisfy? |
| [Core §10](https://json-schema.org/draft/2020-12/json-schema-core#section-10) | [`Schema.Satisfies`](../../JsonSchema/Schema.lean) | Which conditions apply to which children, and how do their results combine? |

`Schema` represents normalized conditions. For example, `.allOf []` expresses a condition every value satisfies. In a document, [§10.2.1.1](https://json-schema.org/draft/2020-12/json-schema-core#section-10.2.1.1) requires a nonempty array for `allOf`. The type `s.Valid` is `{v : Value // s.Satisfies v}`. Whether the schema document itself is valid is a separate question.

`Value` uses `Rat` for numbers, so it can express `1/3` even though no finite JSON numeral denotes it. Objects are lists of fields. Relating these to the JSON Schema data model assumes unique names. The [JSON chapter](../json/README.md) derives the conditions under which text denotes an instance.

## When no schema can tell two values apart

```lean
import JsonSchema
open JsonSchema

example (v w : Value) :
    v.Equivalent w ↔ ∀ s : Schema, s.Satisfies v ↔ s.Satisfies w :=
  Value.equivalent_iff
```

[This theorem](../../JsonSchema/Invariance.lean) characterizes equality by what schemas can observe. In the forward direction, sorting object keys at any depth preserves every condition. For the converse, the single schema `const w` suffices. It accepts `w`, so if it also accepts `v`, the two values are equal.

## Carry evidence into the next layer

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

[`requiredObject`](../../JsonSchema/Object.lean) requires every listed field and allows extra properties by default. This Lean function combines `type`, `required`, `properties`, and `additionalProperties` using the existing vocabulary.

`field` uses the guarantee that the member exists and satisfies its declared subschema. Each `by simp` establishes only membership in the declaration list. Once a profile is checked, reading its address and city needs no further validation. The theorem `lookup_field` ties the returned value to the original instance.

## What a validator must prove

[`Conforms`](../../JsonSchema/Conformance.lean) requires `test s v = true ↔ s.Satisfies v` for every `s` and `v`. Then `Conforms.agree` gives equality of any two such functions, and `Conforms.congr` gives equal answers on equivalent values.

The [reference implementation](implementation.md) proves this contract in [`validate_conforms`](../../implementations/JsonSchemaLean/Correctness.lean). An [exact parser](../json/implementation.md) can supply instances under an explicit policy. Its proof does not cover the CLI’s `Lean.Json.parse` or schema document normalization. The implementation guide lists supported keywords and external checks.

## Open questions

How should we specify the meaning of a schema document before normalization and prove that normalization preserves it?

1. For `$defs` and local `$ref`, separate the rules for locating a target from the argument for termination. Acyclic references within one document offer a first step. Validation currently performs no network access.
2. In [Core §11](https://json-schema.org/draft/2020-12/json-schema-core#section-11), `unevaluatedProperties` and `unevaluatedItems` need the locations evaluated by successful branches. How can we enrich the result while retaining the existing validity theorem?
3. `pattern` and `patternProperties` need a choice of regular expression semantics and resource bounds. Before handling untrusted inputs at scale, plan for depth and work limits with an explicit outcome for resource exhaustion.
