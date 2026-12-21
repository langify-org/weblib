# JSON reference parser

[Specification](README.md) · [日本語](implementation.ja.md)

[`JsonText.parse_exact`](../../implementations/JsonTextLean.lean) proves `parse s = some v ↔ Text s v` for every string and tree. The corresponding byte theorem `parseBytes_iff` gives equivalence to `Wire`. Both cover the whole input.

## Compose with JSON Schema

Run `lake build Weblib JsonTextLean JsonSchemaLean` from the repository root and try the following with `lake env lean --stdin`.

```lean
import JsonTextLean
import JsonSchemaLean
import JsonSchema.FromText
open JsonSchema

def checkText (s : Schema) (input : String) : Option Bool :=
  ((JsonText.parse input).bind fromTree).map (s.validate ·)

example (s : Schema) (input : String) :
    checkText s input = some true ↔ s.AcceptsText input :=
  (acceptsText_iff JsonText.parse_exact Schema.validate_conforms).symm

def name : Schema := .allOf [.assertion (.type .string), .assertion (.minLength 1)]
#eval checkText name "?"          -- none
#eval checkText name r#""""#      -- some false
#eval checkText name r#""京""#    -- some true
```

`none` means that syntax or interpretation failed to yield an instance. `some false` means that the instance failed validation. The [composition theorem](../../JsonSchema/FromText.lean) allows any parser and validator satisfying the same contracts. Here `s` is already a normalized schema. The existing `lake exe validate` command still uses `Lean.Json.parse`.

## Read the proofs

1. The [lexer](../../implementations/JsonTextLean/Lexer.lean) iterates the specification's `Token.next`. Every success consumes input. When no token is found, only whitespace may remain.
2. The [parser](../../implementations/JsonTextLean/Parser.lean) uses token count as a recursion bound. [Soundness and completeness](../../implementations/JsonTextLean/Correctness.lean) show that success gives a derivation and that every derivation fits this bound.
3. [The complete parser](../../implementations/JsonTextLean.lean) requires one value with no remaining tokens. `parseBytes` uses Lean's UTF-8 check and retains a leading BOM, which the grammar rejects.

This implementation is for small inputs and proofs. Deep nesting and long strings can exhaust runtime stack or memory. Also, `fromTree` expands decimal exponents, so even a short numeral can represent a huge rational. Untrusted inputs need a separate resource policy and a way to report exhaustion.

## External comparison

The optional check uses a [pinned JSONTestSuite revision](https://github.com/nst/JSONTestSuite/tree/1ef36fa01286573e846ac449e8683f8833c5b26a/test_parsing). On Linux we used a 256 MiB stack limit for the test process to accommodate deep nesting.

```sh
lake build jsonSuite
suite=$(mktemp -d)
rev=1ef36fa01286573e846ac449e8683f8833c5b26a
git -C "$suite" init -q
git -C "$suite" fetch --depth=1 https://github.com/nst/JSONTestSuite.git "$rev"
git -C "$suite" checkout -q FETCH_HEAD -- test_parsing
(ulimit -s 262144 && .lake/build/bin/jsonSuite "$suite/test_parsing")
```

The [runner](../../tests/json/Suite.lean) passes bytes directly to the parser. All 95 `y_` and 188 `n_` outcomes matched. Of 35 discretionary `i_` inputs, 21 were accepted and 14 rejected. `bash tests/check.sh` builds the runner and audits proofs and axiom dependencies. Fetching and running the external JSONTestSuite is a separate step.
