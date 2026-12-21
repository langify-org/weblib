# First example · Checking a leap day

[Documentation](../README.md) · [日本語](date.ja.md) · [Lean definitions](../../Spec/FullDate.lean)

An API accepts a date of birth. Checking the digits and hyphens alone lets `2025-02-29` through. Two rules matter here.

| Input | Has the required shape | Names a calendar day |
| --- | --- | --- |
| `2024-02-29` | Yes | Yes |
| `2025-02-29` | Yes | No |
| `2024-2-29` | No | Cannot be read in this format |

The `full-date` production in [RFC 3339 §5.6](https://www.rfc-editor.org/rfc/rfc3339.html#section-5.6) uses four digits for the year and two each for the month and day, separated by hyphens. [Section 5.7](https://www.rfc-editor.org/rfc/rfc3339.html#section-5.7) gives day limits by month and leap year.

## Try it

In a [project using Weblib](../../README.md) or a checkout, save this as `DateExample.lean` and run `lake lean DateExample.lean`.

```lean
import FullDate
open FullDate

#eval isValid "2024-02-29"  -- true
#eval isValid "2025-02-29"  -- false
#eval isValid "2024-2-29"   -- false

example (s : String) (h : Valid s) : Shape s := h.shape
```

Each `#eval` computes one answer. The last line asks Lean to check a proof about every string. It produces no output on success.

| Code | Reading |
| --- | --- |
| `(s : String)` | Choose any string and call it `s` |
| `(h : Valid s)` | Call the evidence that it denotes a date `h` |
| `: Shape s` | Show that the string has the required shape |
| `:= h.shape` | Apply [`Valid.shape`](../../Spec/FullDate.lean) to the evidence |

The converse fails. The second row of the table supplies a counterexample.

```lean
import FullDate
open FullDate

example : Shape "2025-02-29" ∧ ¬Valid "2025-02-29" := by
  rw [← parse_iff, ← isValid_iff]
  decide +kernel
```

Read `∧` as “and” and `¬` as negation. The proof rewrites the two conditions using their corresponding checks, then asks Lean to compute the answer.

## What the proof covers

[`isValid_iff`](../../Spec/FullDate.lean) says the check succeeds exactly when the string denotes a day. The theorem `unique` says that day is uniquely determined.

Weblib uses the calendar in Lean’s `Std.Time.PlainDate`. Agreement of that calendar with all the RFC rules remains a separate question. Times, offsets and leap seconds are outside this definition.

The default JSON Schema dialect treats `format: "date"` as an annotation. This example invokes the [date checker](../../Spec/JsonSchema/Formats.lean) directly. See [document evaluation](../jsonschema/document.md) for the conditions under which format checks affect a verdict.

Continue with [deriving types from grammar](abnf.md) to see how the digits are represented, or [JSON Schema](../jsonschema/README.md) to put conditions on values.
