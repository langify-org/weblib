# Reuse review

[Documentation](../README.md) · [日本語](reuse.ja.md) · [Trust policy](../../policy/trust.md) · [Upstream candidates](upstream.md) · [Standards progress](../progress/targets.md)

On 2026-12-21 we checked representative declarations and consumers in all nine Spec and four Impl families at [2969281](https://github.com/langify-org/weblib/tree/2969281101e9431a6a567db52b1c68ea98382ace) with Lean 4.37.1. For the current set of external Lean dependencies, consult the [reviewed packages](../../policy/lean.json) and [Lake lock](../../lake-manifest.json).

## First opportunities

**Batteries already has the lemma.** [`JsonText.Model.defined`](../../Spec/JsonText/Model.lean) uses the fact that a list traversal with `mapM` succeeds exactly when each element can be interpreted. Its private `mapM_defined` can be replaced by [`List.isSome_mapM`](https://github.com/leanprover-community/batteries/blob/18769424d1fbdc9c879be31a1c59d2f3aa5622b1/Batteries/Data/List/Lemmas.lean#L360).

In a separate checkout we used the [example review](../../policy/trust.md#add-update-or-remove-a-lake-dependency), imported `Batteries.Data.List.Lemmas`, removed the private proof and changed its two uses. The isolated Spec build, full proof audit and five comparison suites passed in Nix. We deferred adding a dependency for every consumer to replace a single short proof. Make this substitution when introducing Batteries.

**Mathlib and CSLib work together in Spec.** In a second checkout we pinned [Mathlib v4.37.1](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Computability/Language.lean), [CSLib v4.37.1](https://github.com/leanprover/cslib/blob/96d264a41f1584f752bfc3f1542e13349eed8526/Cslib/Computability/Automata/EpsilonNA/OfRegularExpression.lean) and eight transitive dependencies. The isolated Nix Spec build and axiom audit passed with the [ABNF bridge](../../examples/Mathlib/Language.lean) for choice, concatenation and repetition, plus an application of `RegularExpression.language_toEpsilonNA`. Lean recommended using the module system for the Mathlib import. The CSLib theorem covers regular expressions. A translation from recursive ABNF would require separate justification.

## Decisions by family

| Family | Reuse and scope |
| --- | --- |
| [Abnf](../../Spec/Abnf.lean) | Use the bridge for language operations. Distinguish derivations with recursion and ambiguous choice from the [Codec](../../Spec/Abnf/Codec/Basic.lean) contract for returning a value |
| [Abnf.Source](../../Spec/Abnf/Source.lean) | The strict reader and `abnf%` share a grammar. Only excerpts get margin and newline repair. See [why search retains all alternatives](../standards/reuse.md) |
| [Abnf.Decimal](../../Spec/Abnf/Decimal.lean) | `String.toNat?` in Lean 4.37.1 accepts `1_000`. Use `parse_iff` for nonempty ASCII digits, `star_iff` for `*DIGIT`. [SSE delays](../../Spec/Sse/Events.lean) require a value. [URI ports](../../Spec/Uri/Authority.lean) may be empty. [JSON numbers](../../Spec/JsonText/Number.lean) reuse the positional value after checking their own grammar |
| [FullDate](../../Spec/FullDate.lean) | Use ABNF for field widths and `Std.Time.PlainDate` for the calendar. February 30 has a grammatical spelling |
| [Uuid](../../Spec/Uuid.lean) | Use `Abnf.check_iff` for spelling. Generation and version semantics remain separate |
| [Utf8](../../Spec/Utf8.lean) | Reuse the proof relating `ByteArray.validateUTF8` to the grammar. The string decoding lemma is an upstream candidate |
| [Uri](../../Spec/Uri/Grammar.lean) | Preserve port spelling. The [port example](../../examples/Porting/Port.lean) distinguishes generic syntax from an endpoint |
| [Http](../standards/http.md) | Use typed ABNF for media types and dates, `Std.Time.PlainDate` for the calendar and `List.Perm` for parameter equivalence. See the review below |
| [Sse](../../Spec/Sse.lean) | Reuse ABNF and `Utf8.decode_iff` for producers. Each byte in `80 80` must produce U+FFFD on receipt. Lean 4.37.1 `String.fromUTF8Lossy` groups them into one replacement |
| [JsonPointer](../../Spec/JsonPointer/Derived.lean) | Exploit agreement between ABNF and the [`List.splitOn` decoder](../../Spec/JsonPointer/Token.lean). Decoding `~01` produces `~1` |
| [JsonText](../../Spec/JsonText/Model.lean) | See the Batteries trial above. Preserve duplicate names and lone surrogates until interpretation applies a receiver profile |
| [JsonRpc](../../Spec/JsonRpc/Batch/Permutation.lean) | Use `List.Perm` to preserve ID multiplicity. The protocol defines silence on notification |
| [JsonSchema](../../Spec/JsonSchema/Equality.lean) | Reuse `Rat` and `List.mergeSort`. Distinguish object order from array order and use each standard's [format checks](../../Spec/JsonSchema/Formats.lean) |
| [JsonData](../../Decide/JsonData/Recursion.lean) | Share a recursion lemma between JSON-RPC and JSON Schema. The general tree result is an upstream candidate |
| [JsonTextDecide](../../Decide/JsonTextDecide/Parser.lean) | Keep order and duplicates in the parsed tree. A `Lean.Json` map would lose distinctions at this stage |
| [JsonRpcDecide](../../examples/JsonRpcServer/Wire/Render.lean) | Use `Lean.Json` for values. Read the rendering proof against the [Printed](../../examples/JsonRpcServer/Wire/Printed.lean) relation |
| [JsonSchemaDecide](../../Decide/JsonSchemaDecide/Correctness.lean) | Reuse `List.countP` lemmas and `satisfies_congr`. Retain the keyword semantics in Weblib |

For [Interop](../../Interop/WeblibInterop.lean), consider [Plausible](https://github.com/leanprover-community/plausible/tree/a8bf4891aaf66ddc65658bd750547a9bf92d24e9) for generation and shrinking. External processes, failure replay and observation counts would still need integration. This substitution has not been tested.

## HTTP reuse review (2026-12-22)

- In Lean 4.37.1 `Std.Http.Header.Name.ofString?` accepts `" x-tESt "` as `"x-test"`. `Value.ofString?` removes the edge line breaks of `"\ra\n"` ([executable checks](../../examples/Http/Endpoint.lean)). After [H1 decoding](https://github.com/leanprover/lean4/blob/v4.37.1/src/Std/Http/Protocol/H1/Parser.lean#L351) replaces `0xff` with U+FFFD, the original byte cannot be recovered. Keep `List UInt8` and the occurrence order before extraction. Use `Std.TreeMap` for the index.
- [Mathlib languages](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Computability/Language.lean) and the [Weblib bridge](../../examples/Mathlib/Language.lean) express the set of accepted words. The two allocations of whitespace in `a/b; ;` and the number of members in `a,b` need derivations. Project [typed trees](../../Spec/Http/MediaSyntax.lean) into spelling and prove agreement with a [specialized scanner](../../Decide/HttpDecide/MediaType.lean) on unbounded input. [Batteries `List.isSome_mapM`](https://github.com/leanprover-community/batteries/blob/18769424d1fbdc9c879be31a1c59d2f3aa5622b1/Batteries/Data/List/Lemmas.lean) covers success. Even when names repeat we also need the values and their order.
- [CSLib `SubsequentialTransducer.evalFrom`](https://github.com/leanprover/cslib/blob/96d264a41f1584f752bfc3f1542e13349eed8526/Cslib/Computability/Automata/DA/Transducer.lean) includes final output. The [CRLF splitter](../../Decide/HttpDecide/CRLF.lean) retains a chunk-final CR until LF makes a break or end of input makes it data. SSE gives a lone CR a different meaning. Here `List.foldl_append` suffices for chunk invariance. No additional Lake dependency.
