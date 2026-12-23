# Upstream candidates

[Documentation](../README.md) · [日本語](upstream.ja.md) · [Trust policy](../../policy/trust.md) · [Reuse review](reuse.md)

| ID | Local result | Proposed home | Status |
| --- | --- | --- | --- |
| [U1](#u1) | [`Utf8.decode_iff`](../../Spec/Utf8.lean) | Lean Init | Prototype |
| [U2](#u2) | [`JsonData.member_smaller`](../../Decide/JsonData/Recursion.lean) | Lean Std | Prototype |
| [U3](#u3) | [`Abnf.Codec.parse_iff`](../../Spec/Abnf/Codec/Basic.lean) | CSLib | Deferred |
| [U4](#u4) | [`Form.mem_readings`](../../Spec/Abnf/Source/Search.lean) | CSLib | Deferred |
| [U5](#u5) | [`Uri.mapM_iff`](../../Decide/UriDecide/Normalization.lean) | Lean Init | Prototype |
| [U6](#u6) | [`Sse.drive_pipe` and `Sse.drive_iff`](../../Decide/SseDecide/Run.lean) | CSLib | Prototype |
| [U7](#u7) | [`Stops.unique`](../../Spec/Http/Span.lean) | Lean Init | Prototype |

On 2026-12-21 we tested U1 and U2 in isolation on Lean 4.37.1. Both used only the allowed axioms. Source searches covered [Lean](https://github.com/leanprover/lean4/tree/952a7c95d34eb3f585da0b1c14c5d4c34e6d5e9a/src), [Batteries](https://github.com/leanprover-community/batteries/tree/d733b2eca872d90737392186b2180126595e9420/Batteries) and related PR titles. Check for equivalent results again before proposing. No external submissions have been made.

**Before submission.** Follow the [upstream contribution rules](../../policy/trust.md#contribute-upstream): check the [Weblib license](../../LICENSE), [third-party notices](../../THIRD_PARTY_NOTICES.md) and authority to submit each result under the recipient's terms, and obtain explicit human authorization before posting externally.

## U1

`String.fromUTF8? bytes = some s ↔ s.toUTF8 = bytes`

- [JSON wire](../../Spec/JsonText/Wire.lean) and [URI percent decoding](../../Spec/Uri/Percent.lean) use both directions. The proof works with implicit `Init` alone. Keep the RFC grammar equivalence in Weblib. Check naming and the preferred direction of the simplification rule with [Lean](https://github.com/leanprover/lean4/blob/master/CONTRIBUTING.md).

## U2

`(t : Std.TreeMap.Raw α β cmp) → (p : α × β) → p ∈ t.toList → sizeOf p.2 < sizeOf t`

- [Rendering JSON-RPC](../../examples/JsonRpcServer/Wire/Render.lean) and [converting Schema values](../../Decide/JsonSchemaDecide/Value.lean) recurse into children. The prototype takes `[SizeOf α]` and `[SizeOf β]` for types in `Type`, with only [`Std.Data.TreeMap.Raw.Basic`](https://github.com/leanprover/lean4/blob/v4.37.1/src/Std/Data/TreeMap/Raw/Basic.lean). It still uses the internal tree representation in the proof. Check whether the upstream lemma should cover dependent maps too.

## U3

- [Dates](../../Spec/FullDate.lean) and [pointers](../../Spec/JsonPointer/Derived.lean) use the same ABNF codec. A general parser would relate complete readings to language membership and require injective rendering for the reverse round trip. Revisit when there is a concrete second grammar formalism. Check [CSLib](https://github.com/leanprover/cslib/tree/9f38e78873843c91d6cdd65feb01e715844091e2/Cslib/Computability) and the existing [Mathlib bridge](../../examples/Mathlib/Language.lean) then.

## U4

- [Strict source](../../Spec/Abnf/Source.lean) and [indented excerpts](../../Spec/Abnf/Notation.lean) use a typed grammar with recursion guarded by delimiters. Every finite interpretation appears in a prefix search bounded by input length. A search of [CSLib](https://github.com/leanprover/cslib/tree/f2d2f7df9244603c6473a12a37ed06e1898f8f91/Cslib/Computability) and [Mathlib](https://github.com/leanprover-community/mathlib4/blob/7181a04e98878d9c14ea94c3f07ef3e639b3945f/Mathlib/Computability/ContextFreeGrammar.lean) and their open grammar proposals found language and derivation models. This result also recovers semantic values. Revisit a general alphabet and a CSLib proposal when a second source notation needs this recursion pattern.

## U5

- [URI normalization](../../Decide/UriDecide/Normalization.lean) uses `Option.mapM f x = some y ↔ Option.Rel R x y` for authority, user information, query and fragment when `f a = some b ↔ R a b`. The absent case succeeds with `none`. Failure on a present field rejects the key. An isolated proof and example used only `Init` on Lean 4.37.1. Checked the [Lean Option lemmas](https://github.com/leanprover/lean4/tree/c006fbbdd8dd2a0bbb44d8e41e2c2e2515fe325e/src/Init/Data/Option), [Mathlib](https://github.com/leanprover-community/mathlib4/tree/06c742296d5384fce9a7c5487ff5fd95b3fb2700/Mathlib/Data/Option), Batteries and open proposals. Existing case lemmas suffice for the proof. Check interest in the relational statement versus specializing to the graph of `f` before submitting.

## U6

- [Streaming SSE](../../Decide/SseDecide.lean) composes a byte decoder, a line scanner and an event processor. `drive_pipe` equates their fused run with successive passes, preserving both resumable states and every output in order. `drive_iff` lifts a single-step equivalence to [relational runs](../../Spec/Sse/Run.lean). An isolated proof and example used only `Init` on Lean 4.37.1. [CSLib transducers](https://github.com/leanprover/cslib/blob/f2d2f7df9244603c6473a12a37ed06e1898f8f91/Cslib/Computability/Automata/DA/Transducer.lean) expose state and output separately. Checked Mathlib and open proposals as well. When another parser needs composition, relate the pair to `mtr` and `evalFrom` before proposing a general result.

## U7

- [Parameter layout](../../Spec/Http/Layout.lean) and [MIME continuation lines](../../Spec/Http/PartHeaders.lean) use this result. If `x ++ y = u ++ v`, all items of `x` and `u` satisfy `p`, and `y` and `v` are empty or start outside `p`, then `x = u ∧ y = v`. [Init lemmas](https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Data/List/TakeDrop.lean) recover the maximal prefix. [Mathlib](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/List/TakeDrop.lean) relates `span` to the pair `takeWhile` and `dropWhile`. Checked Batteries and open proposal titles too. Verified an isolated proof and an example on `[1,1,2]` with only `Init` on Lean 4.37.1. Look for a consumer outside HTTP before choosing between a uniqueness and a decomposition proposal.

## Updating this list

Keep each candidate ID stable. Add local consumers, the generalized statement, an upstream search summary and the next decision. Track a submission with a URL, then record the outcome and any version adopted here. For a deferral, state the trigger to reopen it. Existing upstream equivalents belong in the [reuse review](reuse.md).
