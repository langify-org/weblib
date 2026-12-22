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

## Messages and targets

In [§6](https://www.rfc-editor.org/rfc/rfc9110.html#section-6) a `Message` consists of the version, control data, two field sections and an optional content stream. A completed observation can have no content (`none`) or content of zero octets (`some []`). A 204 ends at the header section. A 205 prohibits generated content and still needs delimitation. A successful CONNECT starts a tunnel. [Examples](../../examples/HttpMessage.lean) also cover trailer processing, exchange correlation and version selection.

`TargetUri` uses [RFC 3986 resolution](../../Spec/Uri/Resolution.lean), then removes the fragment. `Address.Reference` can preserve a fragment and empty delimiters. Always use parsed addresses, then apply `Address.Valid` for the nonempty host and `Address.Producer` to exclude userinfo. `Origin.Of` defaults absent or empty ports and interprets decimal spelling without a width limit. A local TCP endpoint policy can reject 65536. `Authority` judgments take the actual channel, DNS results and the outcome of certificate checks as evidence. The library performs no network or certificate validation. See the [target examples](../../examples/HttpTarget.lean).

[Connection processing](../../Spec/Http/Connection.lean) removes incoming options from headers and trailers. `Connection.Strips.no_leak` holds for both sections before any replacement. The next hop sets its own version. The usual cache, proxy and scheme handler order is a routing profile. [Via and Upgrade examples](../../examples/HttpRouting.lean) distinguish compatible protocol history, ordered layers and the 100-before-101 requirement. The recursive grammar now carries `Grammar.CommentText`. A custom `Grammar.Rule` that accesses recursion directly should use `Grammar.commentText` for spelling and `Grammar.comment` for the original escape advice.

## Representation and method contracts

[Representation examples](../../examples/HttpRepresentation.lean) keep order across the coding stack and preserve leading zeros before numeric interpretation. `ContentLength.read_iff` separates strict generation, optional repair and bounded tolerance of empty list members. `ContentLength.Agreement.no_conflict` rules out a reading when any two numerals disagree. `Coding.Applies.inverse` assumes lossless transforms on encoded data. The caller supplies the compression codecs, the selected representation and the field definitions.

[Method effects](../../Spec/Http/Method.lean) concern the requested resource state. `Method.Stable.repeat` equates any positive number of applications of a stable effect with one application. Logging, concurrent changes and the response status can differ. The [method examples](../../examples/HttpMethods.lean) distinguish proxy retry constraints, explicit freshness and same-target POST reuse. Applying a complete cache policy additionally requires RFC 9111.

## Context and response handling

- [Dates](../../Spec/Http/Date.lean) have three accepted forms and one sender form. The caller provides the UTC clock and permitted leap-second dates. The receiver compares the full timestamp at the 50-year boundary for a two-digit year.
- [RFC 5322](https://www.rfc-editor.org/rfc/rfc5322.html) supplies the mail date constraints and the mailbox grammar. `From.mailbox false` checks current syntax. `From.valid` also permits obsolete forms that survive HTTP field constraints. [RFC 5646 §2.1](https://www.rfc-editor.org/rfc/rfc5646.html#section-2.1) supplies the tag grammar. These are separately tracked editions for the referenced sections. No mail delivery, language registry validity or full coverage of either document is claimed.
- [Context examples](../../examples/HttpContext.lean) distinguish omitted and explicit empty fragments on redirects. `Expect.Head.Origin.no_wait` excludes waiting for content when the head triggers an immediate decision. `Quality.Wire.Represents` relates a decimal to an integer in 0…1000 by cross multiplication. `TE.parse` can read a final q as a transfer parameter or a weight. `TE.read` reserves q and trailers for control meanings.
- [Status examples](../../examples/HttpStatus.lean) separate three digits, valid HTTP status, unknown-code fallback and recovery as a 5xx. `Status.Finishes.only_final` excludes a second final code. `Redirect.Method.preserve` protects 307 and 308. `Redirect.Plan.rebuild` returns a residual request. Regenerate automatic fields for the new target before sending. `Status.Failure.Explains` checks an explanation against observed facts. A permitted status is one possible server choice. The caller supplies decoded challenges, capability information and application decisions.
