# Choosing definitions from Lean, Std and Mathlib

[Documentation](../README.md) · [Map](README.md) · [日本語](reuse.ja.md) · [Port a clause](porting.md)

For package decisions, see the [dependency policy](../../policy/README.md) and [reuse review](../../policy/reuse.md).

A dictionary can hide the fact that an object contained a key twice. Before choosing a library type, take two inputs the standard distinguishes and check that the type preserves the difference. The comparisons below used Lean and Mathlib v4.37.1. Weblib builds with the Lean distribution alone.

## Check what a conversion preserves

- Both `2024-02-29` and `2025-02-29` match the `full-date` production in [RFC 3339 §§5.6–5.7](https://www.rfc-editor.org/rfc/rfc3339.html#section-5.6). With calendar constraints, only the former denotes a date. Both cases have [Lean proofs](../../examples/Porting/Date.lean).
- In [RFC 3986 §3.2.3](https://www.rfc-editor.org/rfc/rfc3986.html#section-3.2.3), `port = *DIGIT` admits `65536`. The [port example](../../examples/Porting/Port.lean) proves membership and that the number is outside `UInt16`. We observed with `#guard` that `Std.Http.URIReference.parse?` accepts `x://example.com:65535/` and rejects `x://example.com:65536/`. Choose the type according to whether the question concerns generic syntax or a connection endpoint.

A `UInt16` would exclude some legal port spellings at the syntax stage. For dates, checking calendar constraints is precisely what `Valid` requires. The intended judgment determines when to convert.

## Types and functions in Lean and Std

| Need | Definition | Scope |
| --- | --- | --- |
| Bytes, characters, escapes | `ByteArray`, `Char`, `String`, `Fin 65536` | [JSON code units](../../Spec/JsonText/Unicode.lean) retain isolated surrogates. Use `String` after successful decoding to scalars |
| Objects | `List (α × β)` and [`Lean.Json.obj`](https://github.com/leanprover/lean4/blob/v4.37.1/src/Lean/Data/Json/Basic.lean) | The latter contains a tree map. Keep lists where duplicate detection or source order matters, then convert for RPC |
| Numbers, indices, order | `Nat`, `Int`, `Rat`, `Fin n`, `List.Perm` | [Exact decimals](../../Spec/JsonText/Number.lean), [rational values in Schema](../../Spec/JsonSchema/Value.lean), permutations of batches. Some rationals have no finite decimal spelling |
| Reading text | [`Std.Internal.Parsec.String`](https://github.com/leanprover/lean4/blob/v4.37.1/src/Std/Internal/Parsec/String.lean) | The [ABNF source grammar](../../Spec/Abnf/Source/Form.lean) retains all readings. A space can precede another element or a slash. Use a separate scanner with a completeness proof |
| Calendar | [`Std.Time.PlainDate.ofYearMonthDay?`](https://github.com/leanprover/lean4/blob/v4.37.1/src/Std/Time/Date/PlainDate.lean) | The [date definition](../../Spec/FullDate.lean) uses a partial function that rejects impossible dates. Agreement with RFC 3339 in general remains open |
| IP addresses | [`Std.Net.IPv4Addr.ofParts` and `IPv6Addr.ofParts`](https://github.com/leanprover/lean4/blob/v4.37.1/src/Std/Net/Addr.lean) | Useful after obtaining four `UInt8` or eight `UInt16` components. Spelling and zero compression need separate proofs |
| URIs | [`Std.Http.URI.Port`](https://github.com/leanprover/lean4/blob/v4.37.1/src/Std/Http/Data/URI/Basic.lean) | Numeric ports use `UInt16`. The generic URI grammar permits a wider range |

## Relating ABNF to Mathlib

This optional example connects Weblib to Mathlib in a separate checkout. Using Weblib alone requires only Lean.

[Mathlib's `Language Nat`](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Computability/Language.lean) is a set of lists of natural numbers. Map an expression `e` to `{xs | Derives g e xs}`. The [bridge](../../examples/Mathlib/Language.lean) proves these equations for arbitrary grammars `g`, including recursive ones.

| ABNF | Operation on languages | Theorem |
| --- | --- | --- |
| `a / b` | Union `A + B` | `language_alt` |
| `a b` | Concatenation `A * B` | `language_seq` |
| `*a` | Zero or more finite concatenations `KStar.kstar A` | `language_star` |

Choice order cannot alter membership. Factorizations need not be unique. A translation into [context-free grammars](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Computability/ContextFreeGrammar.lean) would require lowering ranges and repetition to finite rules and proving language equality. [Regular expressions](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Computability/RegularExpressions.lean) are useful for the regular fragment. ECMA-262 syntax and backreferences require further treatment.

### Check the proofs

Run from the repository root. Replace `/path/to/mathlib4` with a checkout of [this Mathlib v4.37.1 commit](https://github.com/leanprover-community/mathlib4/commit/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). The default `lake build` and `lake test` omit this optional file.

```sh
lake build Abnf
root=$PWD
(
  cd /path/to/mathlib4
  lake exe cache get Mathlib/Computability/Language.lean
  lake env bash -c 'LEAN_PATH="$1/.lake/build/lib/lean:$LEAN_PATH" lean "$1/examples/Mathlib/Language.lean"' _ "$root"
)
```
