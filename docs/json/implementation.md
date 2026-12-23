# JSON reference parser

[Documentation](../README.md) · [Specification](README.md) · [日本語](implementation.ja.md)

`JsonText.parse` reads a JSON text into a tree. It preserves all entries, including repeated names.

[`JsonText.parse_exact`](../../Decide/JsonTextDecide.lean) proves `parse s = some v ↔ Text s v` for every string and tree. The corresponding byte theorem `parseBytes_iff` gives equivalence to `Wire`. Both cover the whole input.

The [`ExactParser`](../../Spec/JsonText/Conformance.lean) contract is stronger than the acceptance obligation in RFC 8259 §9. It specifies the exact input language and the returned tree.

## Compose with JSON Schema

Run `lake build Weblib JsonTextDecide JsonSchemaDecide` from the repository root and try the following with `lake env lean --stdin`.

```lean
import JsonTextDecide
import JsonSchemaDecide
import JsonSchema.FromText
open JsonSchema

def checkText (s : Schema) (input : String) : Option Bool :=
  ((JsonText.parse input).bind fromTree).map (s.validate ·)

example (s : Schema) (input : String) :
    checkText s input = some true ↔ s.AcceptsText input :=
  (acceptsText_iff JsonText.parse_exact Schema.validate_conforms).symm

def name : Schema := .allOf [.assertion (.type .string), .assertion (.minLength 1)]
#eval checkText name r#"{"a":0,"a":1}"#  -- none
#eval checkText name "?"          -- none
#eval checkText name r#""""#      -- some false
#eval checkText name r#""京""#    -- some true
```

| Input | Result | Deciding step |
| --- | --- | --- |
| `{"a":0,"a":1}` | `none` | `fromTree` rejects duplicate names in a grammatical tree |
| `?` | `none` | The parser rejects the syntax |
| `""` | `some false` | The empty string fails `minLength` |
| `"京"` | `some true` | The string has at least one character |

The proof characterizes exactly when the result is `some true`. The return value alone cannot distinguish the two causes of `none`. The theorem `acceptsText_iff` also applies to other parsers and validators satisfying the same contracts. Here `s` is already a Lean value. The [`validate` command](../jsonschema/implementation.md) reads a schema document through a different path.

## Read the proofs

1. The [lexer](../../Decide/JsonTextDecide/Lexer.lean) iterates the specification's `Token.next`. Every success consumes input. When no token is found, only whitespace may remain.
2. The [parser](../../Decide/JsonTextDecide/Parser.lean) uses token count as a recursion bound. [Soundness and completeness](../../Decide/JsonTextDecide/Correctness.lean) show that success gives a derivation and that every derivation fits this bound.
3. [The complete parser](../../Decide/JsonTextDecide.lean) requires one value with no remaining tokens. `parseBytes` uses Lean's UTF-8 check and retains a leading BOM, which the grammar rejects.

This implementation is for small inputs and proofs. Deep nesting and long strings can exhaust runtime stack or memory. Also, `fromTree` expands decimal exponents, so even a short numeral can represent a huge rational. Untrusted inputs need a separate resource policy and a way to report exhaustion.

[Comparison with JSONTestSuite](../../Interop/README.md)
