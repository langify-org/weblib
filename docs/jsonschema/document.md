# From two JSON texts to a verdict

[Documentation](../README.md) · [JSON Schema](README.md) · [日本語](document.ja.md) · [Definitions and theorems](../../Spec/JsonSchema/Document.lean) · [Example](../../examples/JsonSchema/References.lean)

JSON Schema lets a document refer to another rule with `$ref`. Here the rule called `named` checks the name, and the surrounding schema rejects any leftover fields.

```json
{
  "$defs": {
    "named": {
      "type": "object",
      "properties": {"name": {"type": "string"}},
      "required": ["name"]
    }
  },
  "$ref": "#/$defs/named",
  "unevaluatedProperties": false
}
```

`{"name":"Ada"}` passes. The referenced `properties` checks `name` and reports that location on success. With `{"name":"Ada","age":36}`, the remaining property `age` fails the `false` schema in `unevaluatedProperties`.

Replace `unevaluatedProperties` with `additionalProperties` and even the first instance fails. The latter sees only `properties` and `patternProperties` in its own schema object. The declaration inside the referenced schema lives elsewhere. This distinction explains why an evaluation must track **which locations it covered**. See [Core §10.3.2](https://json-schema.org/draft/2020-12/json-schema-core#section-10.3.2) and [§11](https://json-schema.org/draft/2020-12/json-schema-core#section-11).

## Is the verdict unique?

[`Judgment rules env uri schema input r`](../../Spec/JsonSchema/Document.lean) combines three facts.

1. `Describes` reads the schema text and checks keyword arguments and subschema positions.
2. `InstanceOf` interprets the instance text. Both steps use the [same JSON receiver policy](../json/README.md).
3. `Evaluates` builds an index starting at the retrieval URI and requires a finite derivation of the result `r`.

The result is either `.valid covered` or `.invalid`. If a derivation exists, the result is unique. For any exact parser, such a derivation exists exactly when a bounded check produces that result at some depth.

```lean
import JsonSchema
open JsonSchema.Draft202012

example (a : Judgment rules env uri schema input r)
    (b : Judgment rules env uri schema input t) : r = t :=
  a.unique b

example {parse} (p : JsonText.ExactParser parse) :
    Judgment rules env uri schema input r ↔
      ∃ n, checkText parse rules env uri schema input n = some r :=
  judgment_iff p
```

[`Derives`](../../Spec/JsonSchema/Document/Evaluation.lean) has two rules. A completed plan supplies its result. A query requires a derivation for the child and a derivation for the continuation using that answer. Neither rule mentions depth. By `run_stable`, increasing the depth bound preserves every verdict already obtained.

**There may be no verdict.** An unresolved reference or an address collision does not establish that the instance is invalid. `checkText` can also return `none` when the depth bound is too small. Use `read` and `run` separately to inspect the cause. [`no_verdict`](../../examples/JsonSchema/References.lean) proves that in the example's local environment, the document corresponding to `{"$ref":"#"}` has no finite verdict on any instance.

```sh
lake build JsonTextLean JsonSchemaLean
lake env lean examples/JsonSchema/References.lean
```

## Read by clause

| Source | Lean definitions |
| --- | --- |
| [Core §§7–8](https://json-schema.org/draft/2020-12/json-schema-core#section-7) | [Vocabularies](../../Spec/JsonSchema/Document/Vocabulary.lean) and [syntax](../../Spec/JsonSchema/Document/Syntax.lean). `$schema` selects a dialect. Registered meta-schemas provide `$vocabulary` declarations. An unknown required vocabulary stops processing. Unknown keywords have opaque values |
| [Core §8.2](https://json-schema.org/draft/2020-12/json-schema-core#section-8.2) | [Indexing and references](../../Spec/JsonSchema/Document/References.lean) account for `$id`, [JSON Pointer](https://www.rfc-editor.org/rfc/rfc6901.html) and anchors. `$dynamicRef` searches from the outermost resource only when the static target is a dynamic anchor |
| [Validation §6](https://json-schema.org/draft/2020-12/json-schema-validation#section-6) | [Individual constraints](../../Spec/JsonSchema/Document/Keywords.lean) reuse normalized predicates. `Environment.correct` requires a proof of [`Conforms`](../../Spec/JsonSchema/Conformance.lean) for their validator |
| [Core §§10–11](https://json-schema.org/draft/2020-12/json-schema-core#section-10) | [Keyword application](../../Spec/JsonSchema/Document/Evaluation.lean) and [combination](../../Spec/JsonSchema/Document/Outcome.lean) track all successful `anyOf` branches and all `contains` matches. Failed branches supply no coverage. Each child has its own local positions |

## What can a validator report?

[`Flag`](../../Spec/JsonSchema/Output.lean) relates three JSON texts, the schema, instance and output. Weblib chooses the minimal output in [Core §12.4.1](https://json-schema.org/draft/2020-12/json-schema-core#section-12.4.1).

| Example output | A text with this meaning exists exactly when |
| --- | --- |
| `{"valid":true}` | `Validates` holds (`Flag.positive`) |
| `{"valid":false}` | There is a derivation of `.invalid` (`Flag.negative`) |

A missing reference alone cannot justify `false`. Whitespace and escaping are left open.

## Assumptions and limits

- `Syntax` and `Environment` default to [the URI grammar and resolver](../standards/addresses.md). Callers supply regex syntax, search and preloaded external resources. Replacing the URI rules requires a separate agreement check. Evaluation performs no network access.
- Under [Validation §§7–9](https://json-schema.org/draft/2020-12/json-schema-validation#section-7), the standard dialect treats `format` as an annotation. A dialect requiring assertions needs a [`Formats`](../../Spec/JsonSchema/Document/Vocabulary.lean) provider. It must cover every standard name and reject at least one string per recognized format. `Formats.Implements` states agreement with each format separately. [`provedFormats`](../../Spec/JsonSchema/Formats.lean) discharges that obligation for six formats given the specified checkers. [Other formats](../standards/README.md) still require external assumptions. Unknown formats stop the reader in this dialect.
- Content decoding, general annotation collection, Basic, Detailed and Verbose output, and full validation against arbitrary meta-schemas are outside this model.
- The [external comparison](../../Interop/JsonSchema/suite.mjs) uses Lean for URI validation and resolution. All 1,392 selected verdicts matched. The comparison uses known schemas, skips regex lexical checks and uses [Node.js RegExp](../../Interop/JsonSchema/regex.mjs) for search. A separate [format comparison](../../Interop/JsonSchema/suite.mjs) matched 234 assertions for six formats.
- The [normalizing CLI](implementation.md) still needs to discharge the premises of `Normalizes.correct`.

Without a format provider, the required flag changes whether vocabulary selection succeeds. Core is implicit when no other vocabulary is selected.

```lean
import JsonSchema
open JsonSchema.Draft202012

example : Vocabulary.select none [(Vocabulary.uri .formatAssertion, .boolean true)] =
    .error (.unsupported (Vocabulary.uri .formatAssertion)) := by rfl

example : Vocabulary.select none [(Vocabulary.uri .formatAssertion, .boolean false)] =
    .ok [.core] := by rfl
```
