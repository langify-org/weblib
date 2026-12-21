# First steps in Lean with February 29

[Documentation](../README.md) · [日本語](date.ja.md) · [Lean definitions](../../Spec/FullDate.lean)

The string `2025-02-29` has the right spelling for a date. February 2025 ends on the 28th. Weblib gives each observation a name.

- `Shape s` — The string `s` follows the pattern `YYYY-MM-DD`
- `Valid s` — The string `s` denotes a calendar day in that format

| Input | `Shape` | `Valid` |
| --- | --- | --- |
| `2024-02-29` | Yes | Yes |
| `2025-02-29` | Yes | No |
| `2024-2-29` | No | No |

The `full-date` production in [RFC 3339 §5.6](https://www.rfc-editor.org/rfc/rfc3339.html#section-5.6) uses four digits for the year and two each for the month and day, separated by hyphens. [Section 5.7](https://www.rfc-editor.org/rfc/rfc3339.html#section-5.7) gives day limits by month and leap year.

## From individual inputs to a theorem

In a [project using Weblib](../../README.md) or a checkout, save this as `DateExample.lean` and run `lake lean DateExample.lean`.

```lean
import FullDate
open FullDate

#eval isValid "2024-02-29"  -- true
#eval isValid "2025-02-29"  -- false
#eval isValid "2024-2-29"   -- false

example (s : String) (h : Valid s) : Shape s := h.shape
```

Each `#eval` prints the result on one input. The final `example` states and proves that every string denoting a calendar day has the required shape. A successful proof produces no output.

| Code | Reading |
| --- | --- |
| `(s : String)` | Choose any string and call it `s` |
| `(h : Valid s)` | Call the evidence that it denotes a date `h` |
| `: Shape s` | Show that the string has the required shape |
| `:= h.shape` | Apply [`Valid.shape`](../../Spec/FullDate.lean) to the evidence |

## Disprove the converse

One well-shaped string without a corresponding day is enough. Run this example in a separate file.

```lean
import FullDate
open FullDate

example : Shape "2025-02-29" ∧ ¬Valid "2025-02-29" := by
  rw [← parse_iff, ← isValid_iff]
  decide +kernel
```

Read `∧` as “and” and `¬` as negation. The two lines after `by` supply the proof.

1. `rw` rewrites `Shape` and `Valid` in terms of their checks. Each `←` uses an equivalence from right to left.
2. `decide +kernel` asks the Lean kernel to compute the resulting decision.

## The calendar assumption

[`Represents`](../../Spec/FullDate.lean) relates a string to a day in the `Std.Time.PlainDate` calendar. The theorem `isValid_iff` connects success of the check to existence of such a day. The theorem `unique` says there is at most one.

Agreement of the Std calendar with all the RFC calendar rules remains open. This example covers `full-date` only. It excludes times, offsets and leap seconds.

Continue with [deriving types from a grammar](abnf.md) or [when JSON Schema enforces date validity](formats.md).
