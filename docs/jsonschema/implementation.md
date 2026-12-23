# JSON Schema reference implementation

[Documentation](../README.md) · [Specification](README.md) · [日本語](implementation.ja.md)

The `validate` command converts a JSON schema document into a Lean `Schema` and uses it to check several values.

Run these commands from the repository root. To use the implementation directly in Lean, first run `lake build JsonSchemaDecide`.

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

## Keywords supported by the CLI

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

The CLI also reports unknown keywords as `unsupported` to make its coverage explicit. [Core §4.3](https://json-schema.org/draft/2020-12/json-schema-core#section-4.3) allows unrecognized keywords as annotations. An unsupported document may be perfectly valid. The compiler does not perform full meta-schema validation.

## Schema normalization

- [Core §4.2.2](https://json-schema.org/draft/2020-12/json-schema-core#section-4.2.2) compares numbers by mathematical value, arrays in order, and objects independently of key order. The [adapter](../../Decide/JsonSchemaDecide/Value.lean) converts decimals to rational numbers. Both `1` and `1.0` are the same integer. `multipleOf` uses exact arithmetic. The theorem `equivalent_of_perm` covers permutations of objects with unique keys. Use unique keys when constructing `.obj` directly in Lean.
- [Core §10](https://json-schema.org/draft/2020-12/json-schema-core#section-10) lets adjacent keywords interact. The [compiler](../../Decide/JsonSchemaDecide/Compile.lean) supplies `items` with the length of `prefixItems` and `additionalProperties` with the names from the local `properties`. Declarations in a different `allOf` branch stay separate.
- Values in `properties` are subschemas. Values of `const` and `default` are data. The shared function [`position`](../../Spec/JsonSchema/Document/Syntax.lean) identifies where to recurse.

## Validation after normalization

```lean
import JsonSchemaDecide
open JsonSchema

example : Conforms Schema.validate := Schema.validate_conforms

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
| Values and equality | [`Value`](../../Spec/JsonSchema/Value.lean) and [`Equivalent`](../../Spec/JsonSchema/Equality.lean) |
| Direct tests on values | [`Assertion.Holds`](../../Spec/JsonSchema/Assertion.lean) |
| Composition and application to children | [`Schema.Satisfies`](../../Spec/JsonSchema/Schema.lean) |
| Executable decision | [`Schema.validate`](../../Decide/JsonSchemaDecide/Validate.lean) |
| Agreement and evidence | [`validate_iff` and `check_iff`](../../Decide/JsonSchemaDecide/Correctness.lean) |

For every normalized schema `s` and value `v`, `s.validate v = true ↔ s.Satisfies v`. Leaf assertions are decidable predicates run with `decide`. Recursive applicators have separately written logical and executable definitions, with a proof of equivalence. For example, `oneOf` counts successful positions. A list of alternatives `[true, true]` therefore rejects every instance.

A successful `s.check v : Option s.Valid` returns the same value with evidence. In the [greeting example](../../examples/Greeting.lean), `Greeting.hasName` turns that evidence into an application fact about the existence of a nonempty name.

| Step | Function | Proof scope |
| --- | --- | --- |
| Read text and convert values | `Lean.Json.parse`, [`Value.ofJson`](../../Decide/JsonSchemaDecide/Value.lean) | Agreement with the grammar and receiver policy remains open |
| Normalize the document | [`Draft202012.compile`](../../Decide/JsonSchemaDecide/Compile.lean) | Preservation of meaning as defined by [`Normalizes`](../../Spec/JsonSchema/Document.lean) remains open |
| Check a value | `Schema.validate` | [`validate_iff`](../../Decide/JsonSchemaDecide/Correctness.lean) proves equivalence with `Satisfies` |

[Comparison with document evaluation](../../Interop/README.md)
