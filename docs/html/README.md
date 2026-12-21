# Which attribute survives?

[Weblib](../../README.md) · [日本語](README.ja.md) · [Registered claims](../standards/claims/html.json)

In `<div id=a ID=b Id=c>`, all three names collide. A tokenizer continuing after errors keeps `id=a` and reports two duplicates. The surviving attributes are identical to those of `<div id=a>`, so the original sequence matters.

| Question | Formalization |
|---|---|
| Is this spelling allowed by [§13.1.2.3][attrs]? | [ValidName](../../Spec/Html/Name.lean) excludes the empty name, controls, noncharacters and six delimiters. [Unique](../../Spec/Html/Name.lean) compares every pair of occurrences using [ASCII case-insensitive matching][ascii]. |
| Where does [§13.2.5.33][state] stop? | [Reads](../../Spec/Html/NameState.lean) consumes `=` but leaves whitespace, `/`, `>` or EOF to the next state. The result records the raw segment. Its projections compute the converted name and the ordered character errors. |
| Which occurrences reach the tag? | [Resolves](../../Spec/Html/Attributes.lean) emits one keep or duplicate event per completed name. `first` preserves the first matching payload, `distinct` gives unique output names, and `count` accounts for every occurrence. |
| Can we process the result again? | `Recovery.stable` gives exactly the original retained sequence with all events marked keep, even after a malformed name. |

At any position, `Recovery.decision` characterizes a duplicate by the presence of the normalized name in the strict prefix. Earlier values and later attributes have no bearing on the decision.

## The bridge between two rules

~~~lean
import HtmlLean
open Html HtmlLean

example {xs : List Attribute} (h : ∀ a ∈ xs, ValidName a.name) :
    duplicates (recover xs) = [] ↔ unique xs = true :=
  agree h
~~~

[The proof](../../Impl/HtmlLean.lean) uses `tokenKey_eq`. On well-spelled names, tokenization produces the key used by the author rule. In general U+0000 is replaced by U+FFFD. The raw names consisting of those two different scalars can collide. The [examples](../../examples/Html.lean) also show why the local spelling rule is insufficient by itself. A literal `<` passes that isolated rule but triggers an unexpected-character error in the tokenizer.

## Boundary and checks

Input to the name state is a preprocessed sequence of Unicode scalars. An existing prefix set by a previous state belongs to the caller. `recover` takes raw name occurrences on one tag with values already supplied. It models continuing after errors. It does not parse complete tags, check element-specific attributes, decode values or construct a DOM.

~~~sh
lake build HtmlLean
lake env lean examples/Html.lean
python3 -IB Interop/Html/compare.py
~~~

The last command checks the [pinned tokenizer case][fixture] for `<x x=1 x=2 X=3>`, including the value and the errors at columns 9 and 13. It downloads the file or reads `WEBLIB_HTML_SUITE` and checks the hash. The [adapter](../../Interop/Html/Attributes.lean) handles the simple tag envelope, splits the fields and calculates columns outside the proofs. The separate registry report runs proof checks only.

[attrs]: https://html.spec.whatwg.org/commit-snapshots/a1476ddbbc67f1aab643300833a1d7c2ba9068d6/#attributes-2
[state]: https://html.spec.whatwg.org/commit-snapshots/a1476ddbbc67f1aab643300833a1d7c2ba9068d6/#attribute-name-state
[ascii]: https://infra.spec.whatwg.org/commit-snapshots/c2d734035beca82816ad108e94051b6b2047c539/#ascii-case-insensitive
[fixture]: https://github.com/html5lib/html5lib-tests/blob/c5495c539ca8a79c3c5107f5f14010bcff9a35d5/tokenizer/test4.test#L301-L307
