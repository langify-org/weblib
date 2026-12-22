# HTTP Semantics

[Standards](README.md) · [日本語](http.ja.md) · [RFC 9110](https://www.rfc-editor.org/rfc/rfc9110.html) · [Inventory](../../standards/inventory/rfc9110.json) · [Examples](../../examples/Http.lean)

Import `Http` for the June 2022 specification or `HttpLean` for the reference operations and their proofs. The inventory keeps unclassified headings in `pendingSections`. Consult individual scopes for the results available so far.

## Field sections

In [§§5–5.6.6](https://www.rfc-editor.org/rfc/rfc9110.html#section-5), a field is a name and value. A section is a list of occurrences. In the example below the second line does not affect the value of `A`.

```lean
import HttpLean
open Http

private def headers : Fields := [⟨"A","x, y"⟩, ⟨"B","first"⟩, ⟨"a","Z"⟩]
private def lists := fun (n : String) => n == "a"

#guard values "a" headers == ["x, y","Z"]
#guard combine lists true " " "A" headers == some (.combined "x, y, Z")
```

[Selection](../../Spec/Http/Fields.lean) ignores ASCII name case. `Selects.unique` and `values_iff` give one stable subsequence for any name. `SameOrder` compares all such subsequences before any recombination. `Proxy.forward_passes` concerns unrecognized headers supplied separately, with connection nominations and local filtering given as inputs. Test both sections with `Sections.check` for sender syntax and repeat restrictions. Supply a correct list-field registry and check each field's specific grammar separately. `Set-Cookie` remains separate. A duplicate `Content-Type` is a conflict.

### Syntax and receipt

- Each character of [field text](../../Spec/Http/Grammar.lean) denotes one octet by value. `octetText` maps bytes into that domain. `octetText_roundtrip` recovers the original sequence even for opaque bytes.
- `Grammar.Reads` uses typed ABNF derivations. `Grammar.parse_iff` covers membership in all complete readings. Distinct derivations can have identical results. Exhaustive enumeration can be expensive on ambiguous input.
- [ListOf](../../Spec/Http/Lists.lean) accepts a nonempty member production. Commas inside a quoted member stay there. Cardinality counts actual members. `sender` has no empty slots. A recipient must choose a reasonable finite budget. The theorem `ListOf.receive` embeds sender derivations at every budget.
- [Recovery](../../Spec/Http/Recovery.lean) is separate from generation. CR, LF and NUL are rejected or individually replaced by SP before trimming. `Recovers.safe` excludes these three in a successful result. Retaining other forbidden controls needs a safe context. The caller supplies transport sizes, limits and evidence about the safety of losing data.

## Media types

[§8.3](https://www.rfc-editor.org/rfc/rfc9110.html#section-8.3) distinguishes a missing declaration from an invalid one. [ContentType](../../Spec/Http/Media.lean) expresses two permitted fallbacks when absent. `chooseType false` disables inspection. The inspection result, registries, applicable content codings and MIME inter-part breaks come from the caller.

`MediaType.Syntax` retains spelling, semicolon slots, quotes, escapes and repeated parameter names. After unquoting, `MediaType.Equivalent` compares lowercase type and subtype and the significant parameters. Names commute with other names. Repeated values of one name keep their order in this comparison profile. Values of `charset` ignore ASCII case. The media definition supplies other case and significance rules. [Verified erratum 7419](https://www.rfc-editor.org/errata/eid7419) identifies `Accept-Charset` as the token context in §8.3.2.

[External comparisons](../../Interop/README.md) cover generated inputs. A proof refers to these Lean definitions and the stated assumptions. Reviewing the transcription against the RFC is a separate task.
