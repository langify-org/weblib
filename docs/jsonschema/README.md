# JSON Schema Draft 2020-12

[Weblib](../../README.md) · [日本語](README.ja.md) · [Design principles](../principles.md)

**Fix a schema and you have a predicate on JSON values.** [Core](https://json-schema.org/draft/2020-12/json-schema-core) defines the data model and how schemas apply. [Validation](https://json-schema.org/draft/2020-12/json-schema-validation) defines assertions such as type and length. Weblib formalizes a reference-free fragment of these specifications.

## Require a nonempty city name

```sh
lake exe validate <<'JSON'
{"schema":{"properties":{"city":{"minLength":1}}},"instances":[{},{"city":5},0,{"city":""}]}
{"schema":{"type":"object","properties":{"city":{"type":"string","minLength":1}},"required":["city"],"additionalProperties":false},"instances":[{"city":"Tokyo"},{"city":""},{},{"city":"Paris","x":false},{"city":1}]}
JSON
```

```text
{"valid":[true,true,true,false]}
{"valid":[true,false,false,false,false]}
```

In the first schema, `properties` applies the subschema only to objects with a `city` member. Only strings are subject to `minLength`. This explains the first three successes. The second schema adds four requirements.

| Condition | Effect |
| --- | --- |
| Outer `type: object` | Require an object |
| `required: ["city"]` | Require a city member |
| Inner `type: string` | Require a string for its value |
| `additionalProperties: false` | Reject names outside the properties declared in this schema object |

The [command](../../examples/JsonSchema/Validate.lean) reads one document per line, compiles each schema once, and checks the supplied instances. The `schema` and `instances` envelope is local to this example.

## What Lean proves

```lean
import JsonSchemaLean
open JsonSchema

def nonempty : Schema :=
  .allOf [.assertion (.type .string), .assertion (.minLength 1)]

#eval nonempty.validate (.str "京")  -- true
#eval nonempty.validate (.num 1)    -- false

example (v : Value) : nonempty.validate v = true ↔ nonempty.Satisfies v :=
  nonempty.validate_iff v

example (v : nonempty.Valid) : nonempty.Satisfies v.val := v.property
```

| Subject | Declarations |
| --- | --- |
| Values and equality | [`Value`](../../JsonSchema/Value.lean) and [`Equivalent`](../../JsonSchema/Equality.lean) |
| Direct tests on values | [`Assertion.Holds`](../../JsonSchema/Assertion.lean) |
| Composition and application to children | [`Schema.Satisfies`](../../JsonSchema/Schema.lean) |
| Executable decision | [`Schema.validate`](../../implementations/JsonSchemaLean/Validate.lean) |
| Agreement and evidence | [`validate_iff` and `check_iff`](../../implementations/JsonSchemaLean/Correctness.lean) |

For every normalized schema `s` and value `v`, `s.validate v = true ↔ s.Satisfies v`. Leaf assertions are decidable predicates run with `decide`. Recursive applicators have separately written logical and executable definitions, with a proof of equivalence. For example, `oneOf` counts successful positions. A list of alternatives `[true, true]` therefore rejects every instance.

A successful `s.check v : Option s.Valid` returns the same value with evidence. In the [greeting example](../../examples/Greeting.lean), `Greeting.hasName` turns that evidence into an application fact about the existence of a nonempty name.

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

## Normalization

- [Core §4.2.2](https://json-schema.org/draft/2020-12/json-schema-core#section-4.2.2) compares numbers by mathematical value, arrays in order, and objects independently of key order. The [adapter](../../implementations/JsonSchemaLean/Value.lean) converts decimals to rational numbers. Both `1` and `1.0` are the same integer. `multipleOf` uses exact arithmetic. The theorem `equivalent_of_perm` covers permutations of objects with unique keys. Use unique keys when constructing `.obj` directly in Lean.
- [Core §10](https://json-schema.org/draft/2020-12/json-schema-core#section-10) lets adjacent keywords interact. The [compiler](../../implementations/JsonSchemaLean/Compile.lean) supplies `items` with the length of `prefixItems` and `additionalProperties` with the names from the local `properties`. Declarations in a different `allOf` branch stay separate.
- Values in `properties` are subschemas. Values of `const` and `default` are data. The function `position` identifies where to recurse.

## When no schema can tell two values apart

```lean
import JsonSchema
open JsonSchema

example (v w : Value) :
    v.Equivalent w ↔ ∀ s : Schema, s.Satisfies v ↔ s.Satisfies w :=
  Value.equivalent_iff
```

[This theorem](../../JsonSchema/Invariance.lean) characterizes equality by what schemas can observe. In the forward direction, sorting object keys at any depth preserves every condition. For the converse, the single schema `const w` suffices. It accepts `w`, so if it also accepts `v`, the two values are equal. [`validate_congr`](../../implementations/JsonSchemaLean/Correctness.lean) transfers invariance to the executable decision.

## Coverage

`Draft202012.ofJson` accepts boolean and object schemas. Omit `$schema` or set it to `https://json-schema.org/draft/2020-12/schema`. These are the supported keywords from [Validation §6](https://json-schema.org/draft/2020-12/json-schema-validation#section-6) and Core.

| Applies to | Keywords |
| --- | --- |
| Any value | `type` (including arrays of types), `enum`, `const` |
| Numbers and strings | `minimum`, `maximum`, `exclusiveMinimum`, `exclusiveMaximum`, `multipleOf`, `minLength`, `maxLength` |
| Arrays | `prefixItems`, `items`, `contains`, `minContains`, `maxContains`, `minItems`, `maxItems`, `uniqueItems` |
| Objects | `properties`, `required`, `additionalProperties`, `propertyNames`, `dependentRequired`, `dependentSchemas`, `minProperties`, `maxProperties` |
| Composition | `allOf`, `anyOf`, `oneOf`, `not`, `if`, `then`, `else` |

The compiler recognizes `title`, `description`, `default`, `examples`, `readOnly`, `writeOnly`, `deprecated`, `$comment`, `format`, `contentEncoding`, and `contentMediaType`. These have no effect on instance validity. The validator does not collect annotations or insert defaults.

| Example | Meaning |
| --- | --- |
| `false` | A valid schema rejecting every instance |
| `{"multipleOf":0}` | `invalid` due to the keyword argument |
| `{"anyOf":[true,{"$ref":"#"}]}` | `unsupported` before returning any validity results |
| Decimal scale greater than 100000 | Conversion stops. The schema compiler reports `resource` |

Weblib also reports unknown keywords as `unsupported` to make its coverage explicit. [Core §4.3](https://json-schema.org/draft/2020-12/json-schema-core#section-4.3) allows unrecognized keywords as annotations. An unsupported document may be perfectly valid. The compiler does not perform full meta-schema validation.

## Trust and checks

`validate_iff` starts with a Lean `Schema` and `Value`. Its scope excludes interpretation of the standard, `Lean.Json.parse` and its handling of repeated keys, correctness of `Value.ofJson` and `Draft202012.compile`, and native execution.

```sh
lake build validate
python3 tests/jsonschema/suite.py
```

The [runner](../../tests/jsonschema/suite.py) selects 2020-12 cases from the top-level validation files and selected numeric cases in a [pinned upstream suite](https://github.com/json-schema-org/JSON-Schema-Test-Suite/tree/b529d5fbf5e200f4723c3a7f895ca1e8aeb07572/validation). It permits untagged groups and the `format-annotation` tag. Decimal precision is preserved in the requests to the native executable. Of the 1,392 selected instances, 920 across 52 files matched expectations and 472 were reported separately as unsupported. The first run downloads the archive and checks its [SHA-256](../../tests/jsonschema/upstream.json). For offline use set `WEBLIB_SCHEMA_SUITE` to the same archive's path.

## Open questions

[MCP](https://modelcontextprotocol.io/specification/2026-07-28/basic) defaults to 2020-12. Its [tools](https://modelcontextprotocol.io/specification/2026-07-28/server/tools) use `inputSchema` and `outputSchema`. The current fragment covers part of that use case.

1. For `$defs` and local `$ref`, separate the rules for locating a target from the argument for termination. Acyclic references within one document offer a first step. Validation currently performs no network access.
2. In [Core §11](https://json-schema.org/draft/2020-12/json-schema-core#section-11), `unevaluatedProperties` and `unevaluatedItems` need the locations evaluated by successful branches. How can we enrich the result while retaining the existing validity theorem?
3. `pattern` and `patternProperties` need a choice of regular expression semantics and resource bounds. Before handling untrusted inputs at scale, plan for depth and work limits with an explicit outcome for resource exhaustion.
