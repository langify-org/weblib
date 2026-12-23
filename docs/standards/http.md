# HTTP fields and Content-Type

[Weblib](../../README.md) · [日本語](http.ja.md) · [Section inventory](../progress/rfc9110.md#scopes) · [External comparisons](../../Interop/README.md#http)

Consider these two lines.

```http
Content-Type: a/b;x="
Content-Type: "
```

Neither value parses as a media type. Join them with a comma and a space and the result parses as `a/b;x=", "`. Now the inserted separator is the parameter value. [`Witness.spliced_type`](../../Spec/Http/MediaWitnesses.lean) proves this for **every** allowed choice of whitespace. A consumer of a combined string alone cannot discover the repetition. [RFC 9110 §§5.2–5.3](https://www.rfc-editor.org/rfc/rfc9110.html#section-5.2) and [§8.3](https://www.rfc-editor.org/rfc/rfc9110.html#section-8.3) make the field definition essential to the decision to combine.

There is also a useful positive result. If the first line is a valid media type, all its commas occur inside complete quoted strings. The next separator cannot be data. [`ContentType.combined_iff`](../../Spec/Http/ContentType.lean) proves that, under this quoting condition on the first line alone, parsing any join gives exactly the same singleton indications as inspecting all occurrences. Thus every repetition fails, even with arbitrary later lines. [Representation](../../examples/Http/Representation.lean) applies this to the parser. Failure alone cannot distinguish repetition from a malformed singleton.

## First keep the lines

[`Field`](../../Spec/Http/Fields.lean) is a pair of octet lists, `Section` a list of fields, `Fields` the header and trailer sections. A transport decoder supplies the lines. Keep its order, spelling and bytes, including `0xff`. `bytes` encodes a Lean string as UTF-8 for examples. A decoder that already merged lines or replaced invalid UTF-8 has lost information.

`Selects n s xs` relates a section to the ordered occurrences of one ASCII case-insensitive name. `[]` means absent and `[[]]` means present with an empty value. Selection is unique and commutes with concatenation. Two sections agree on **every** selection exactly when changing the case of names and swapping adjacent lines with *different* names suffices to get from one to the other ([`sameFields_iff`](../../Spec/Http/Order.lean)). This includes lowercasing names for a different transport. It leaves the original section available to observers that care about spelling or interleaving.

```lean
import Http

open Http

example (h : Reorders s t) :
    ContentType.Observes s result ↔ ContentType.Observes t result :=
  ContentType.Observes.invariant h.sameFields
```

[Proxy](../../examples/Http/Proxy.lean) proves delivery to a recipient that installs a new field definition. The proxy must pass the name and the actual Connection options must leave it end-to-end. [`Proxy.Forwards`](../../Spec/Http/Proxy.lean) checks extraction and valid output around a projection of both sections. The caller supplies a policy for each folded name. [`Extracts`](../../Spec/Http/Recovery.lean) handles outer whitespace and rejection or replacement of CR, LF and NUL. Local processing with no downstream consumer has its own contract.

The same example asks whether the sender can rely on a new `Preview: summary` field. Permitting a shorter reply leaves an old server free to send a full reply. Requiring the summary would break compatibility. [`SafeExtension`](../../Spec/Http/Dictionary.lean) compares the permitted application outcomes with and without the field. `Dictionary.safe_extension` lifts individual compatibility proofs to all unknown fields at once when the domain is closed under removing them.

[`Limits.Releases`](../../Spec/Http/Limits.lean) needs the end of the header section before applying a request. Line, per-name aggregate and section sizes have independent metrics and bounds. The server chooses a 4xx on overflow. Under the [default accounting](../../Spec/Http/Accounting.lean), [`limits.meter.feed`](../../Decide/HttpDecide/Limits.lean) updates counters for a chunk of lines without retaining the values. Rejection means that no continuation could ever fit. Acceptance checks only size. Keep using `release` at the section boundary. An arbitrary measure can decrease when a line arrives, as [Endpoint](../../examples/Http/Endpoint.lean) demonstrates. To justify a client's truncation or discard, prove that the framing and application observations of the **changed** section agree with the original. `Reduce.safe_of_reads` gives a sufficient condition for observers that use only protected names.

## When may an intermediary combine?

1. Supply the field definition. [`ListRegistry`](../../Spec/Http/Combination.lean) carries typed alternatives. `Fields.Repetition` constrains generation across both sections. The response cookie exception allows repeated headers in its own profile and never authorizes joining them. [`Witness.cookie_collision`](../../Spec/Http/FieldExamples.lean) uses the comma allowed in a [cookie path](https://www.rfc-editor.org/errata/eid3444).
2. For the chosen alternative, establish a member sequence on each line and check the aggregate bounds. [`ListRule.Sends`](../../Spec/Http/Lists.lean) and `Receives` separate member count from a recipient's allowance for empty slots. The empty list has its own spelling. The RFC leaves “reasonable” to the recipient. Every sender reading survives every allowance.
3. Prove [`Delimited`](../../Spec/Http/ListInterpretation.lean) once for a member grammar. A member must have a determinate value and end before a separator. Use `Delimited.of_quoted` for a uniquely readable field value whose [data commas are quoted](../../Spec/Http/Commas.lean). Tokens, quoted strings and syntactically valid Content-Type values qualify. This property grants no permission to send multiple lines. Allow an arbitrary field value as a member and `a,b` can represent either one member or two. [`Coalesces.preserves`](../../Spec/Http/Coalesce.lean) gives both directions for the chosen interpretation, even if the next recipient changes its allowance. A definition with competing alternatives still needs its own disambiguation argument.

[Labels](../../examples/Http/Labels.lean) defines a one-to-three member field and uses `coalesce`. On bounded input `Scanner.inspect` distinguishes malformed syntax from the exact slots, so a caller can diagnose both count and allowance failures. [`Groups.read_iff`](../../Spec/Http/Grouping.lean) handles repeated regrouping including malformed input under stronger comma and whitespace hypotheses. Comma-SP is preferred. Other OWS is allowed ([rejected erratum 9162](https://www.rfc-editor.org/errata/eid9162)).

For a complete field interpretation with competing grammars, use [`joinInvariant_iff`](../../Spec/Http/Grouping.lean). Every order-preserving grouping preserves the set of combined readings exactly when every choice of separator OWS between the original lines gives the same set of readings. `ListMerge.invariant` derives the condition for a delimited list with separately readable lines. `Witness.padding_matters` refutes it in the opening example. Transmission permission and validity as an extracted value are separate checks.

## From spelling to processing

```lean
import HttpDecide

open Http

def line (v : String) : Field := ⟨ContentType.name, bytes v⟩

#guard ContentType.observe [] == .absent
#guard ContentType.observe [line ""] == .malformed []
#guard ContentType.observe [line "a/b", line "a/c"] ==
  .repeated (bytes "a/b") (bytes "a/c") []
#guard ContentType.rewrite .standard (bytes "Text/HTML; Charset=\"UTF-8\"") ==
  some (bytes "text/html;charset=utf-8")
```

| Question | Contract |
| --- | --- |
| What did the sender write? | [`MediaType.Reads`](../../Spec/Http/MediaType.lean) records both OWS runs, every semicolon, quoting and quoted-pairs. `a/b; ;` has distinct [typed ABNF trees](../../Spec/Http/MediaSyntax.lean). `Parameters.pack` resolves only the allocation of shared whitespace. `parseMediaType_eq_derived` relates the scanner to the grammar-derived parser including rejection. |
| What data are present? | `Media.Represents` decodes escapes and retains ordered, possibly repeated parameters. [Extraction](../../Spec/Http/Extraction.lean) proves the effect of stripping outer OWS. A trailing space after an empty slot can satisfy `media-type` alone and fail `FieldValue`. `ContentType.Indicates` requires one occurrence satisfying both. |
| What counts as equal? | [`Media.Equivalent`](../../Spec/Http/Equivalence.lean) compares the folded essence and a permutation of significant normalized pairs. Counts matter. Distinct names permit a lookup characterization. `normalize` is idempotent and preserves order. [`Media.key`](../../Decide/HttpDecide/Media.lean) sorts for comparison. A relevant charset is case-insensitive, a multipart boundary is exact. Other names default to exact values. Supply registration-specific rules for relevance and case. |
| What may I send? | [`Generated`](../../Spec/Http/Send.lean) checks placement and the common profile including unique names ([RFC 6838 §4.3](https://www.rfc-editor.org/rfc/rfc6838.html#section-4.3)) and a usable multipart boundary. `Recommended` models the SHOULD to send a known type with enclosed content. `Describes` separately checks the intended meaning. `Rewrites` is a compact, idempotent spelling that forgets empty slots and quote style. |
| Which data may I process? | [`Presents`](../../Spec/Http/Presentation.lean) is a strict profile. Only absence enables the binary default or examination of decoded content. Repetition, malformed input and duplicate parameter names get no silent repair. Selected representation metadata has no enclosed data. The caller supplies content decoding and any inspection. `Generated.delivery_iff` characterizes delivery without inspection. |

[Events](../../examples/Http/Events.lean) uses only Spec. Equivalent checked declarations give the same set of SSE traces if decoding gives the same bytes. [Representation](../../examples/Http/Representation.lean) connects insertion and delivery through the reference API. A media registration may require richer semantics, including aliases or parameters that affect each other. Keep `Media` for these. [Erratum 7419](https://www.rfc-editor.org/errata/eid7419) corrects a negotiation reference in §8.3.2. This API does no negotiation.

For a receiver considering [§2.4](https://www.rfc-editor.org/rfc/rfc9110.html#section-2.4) recovery, [`ContentType.agree`](../../Decide/HttpDecide/Agreement.lean) returns the first usable whole line's reading only when all such readings agree. Matching first and last lines can hide a conflict in the middle. [`candidate_iff`](../../Spec/Http/Agreement.lean) characterizes every strict reading that deletion alone can produce. `EventClient.repairs` gives sufficient conditions for all those choices to dispatch the same traces. Success leaves the original repetition intact. The guarantee excludes receivers that splice lines together.

## Other common productions and limits

- [Grammar](../../Spec/Http/Grammar.lean) and [positions](../../Spec/Http/Position.lean) distinguish OWS, RWS, BWS, nested comments and quoted-pairs. [Endpoint](../../examples/Http/Endpoint.lean) exercises sender prohibitions, preferences and recipient handling. The caller supplies a grammar site that permits a comment or whitespace.
- [HTTP-date](../../Spec/Http/Date.lean) uses the typed ABNF codec for three spellings. Senders generate IMF-fixdate. UTC calendar, weekday and leap adjustment checks follow syntax. Supply leap data, the current time and an initial century for two-digit years. [`Year`](../../Spec/Http/Timestamp.lean) applies the 50-year limit. The initial interpretation and field-specific extra recovery are explicit choices. `Date.robust` checks recovered timestamps too. For a four-digit year [`Robust.relay`](../../Spec/Http/IMF.lean) gives a unique outgoing spelling that any subsequent HTTP clock and century profile can read under the same leap history.
- [Multipart](../../examples/Http/Multipart.lean) starts with an externally delimited message. An arbitrary epilogue prevents recovering message length from a closing boundary ([`Reads.no_length`](../../Spec/Http/Encapsulation.lean)). Use [`Framed`](../../Spec/Http/Part.lean) to isolate the slice before content decoding. Only CRLF separates boundary lines. The initial delimiter may start at byte zero per the published [RFC 2046 §5.1.1](https://www.rfc-editor.org/rfc/rfc2046.html#section-5.1.1) grammar ([held erratum 6776](https://www.rfc-editor.org/errata/eid6776)). [Part headers](../../Spec/Http/PartHeaders.lean) preserve physical lines and continuations. [`writeEntities` and `readEntities`](../../Decide/HttpDecide/Entity.lean) check the envelope and field structure together and preserve folding, omitted versus empty payloads and binary data. Validating all structured MIME fields, subtype rules and recursively encoded parts remains open.
- [Stress exercise](../../examples/Http/Stress.lean) runs with `lake env bash tools/run-lean.sh examples/Http/Stress.lean 150000`. Scanners handle comments by depth, field lookups can share a tree index, and the CRLF splitter accepts arbitrary chunks. The section, input lists and resulting lines can still reside in memory together. Bound input at the transport. The proofs guarantee results for the formal relations, with no time or memory bound.
