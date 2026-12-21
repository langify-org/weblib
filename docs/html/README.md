# From HTML source to tokens

[Weblib](../../README.md) · [日本語](README.ja.md) · [Registered claims](../standards/claims/html.json)

In `<img src=a/>` the slash belongs to the value. In `<img src=a />` it closes the tag. The authoring rules constrain source spellings. The tokenizer describes how to continue even after an error.

~~~lean
import HtmlLean

#eval HtmlLean.tokenize "<img src=a/>"
#eval HtmlLean.tokenize "<img src=a />"
#eval HtmlLean.leading "<!doctype html><title>Weblib</title>"
~~~

[Executable examples](../../examples/HtmlSyntax.lean) check the outcomes. The last call stops on entry to "in head", before inserting the title.

## Scope of the proofs

| [Pinned HTML edition][spec] | Lean model and evidence |
|---|---|
| §13.1 Author syntax | [Predicates](../../Spec/Html/Syntax.lean) describe layout, DOCTYPE, text, comments, CDATA and instructions. For a known element and structured field spellings, the [start tag checker](../../Impl/HtmlLean/Syntax.lean) decides local constraints on quoting, whitespace, ambiguous ampersands, duplicates and slash placement. [Tag omission](../../Spec/Html/Syntax/Omission.lean) takes the intended parent and neighbors as inputs. |
| §§13.1.4, 13.2.5.77–84, 13.5 References | The [table certificate](../../Spec/Html/EntityTable.lean) checks 2,231 keys. [Proofs](../../Impl/HtmlLean/Reference.lean) cover longest matching, decoding of all three permitted forms under arbitrary suffixes, and saturation of the numeric accumulator at 0x110000. |
| §§13.2.3.5, 13.2.5 Tokenization | The [driver](../../Impl/HtmlLean/Tokenizer.lean) realizes the unique run of the [transition relation](../../Spec/Html/Tokenizer.lean). Newline normalization is idempotent. The registry links all 84 state sections. Some reconsumption and reference states share a step. Correspondence between individual transitions and the prose still relies on review and fixtures. |
| §13.2.6 Tree construction | The [first three modes](../../Spec/Html/Tree/Initial.lean) record document mode, implied html and head elements, and other initial nodes. The [driver](../../Impl/HtmlLean/Tree.lean) reaches "in head" on EOF-terminated streams and preserves the unprocessed suffix. Separately, [implied end tags](../../Spec/Html/Tree/Implied.lean) remove exactly the qualifying stack prefix. |
| §13.3 Escaping | [Round trips](../../Impl/HtmlLean/Escape.lean) through the tokenizer for text and double-quoted values assume `CleanText`, excluding NUL, CR, noncharacters and disallowed controls. The theorem `tokenize_title_attribute` reads a whole `<p title="…">` start tag. |

Inputs are decoded Unicode scalar strings. Offsets count scalars from zero after newline normalization. Standalone `tokenize` stays in data mode after a title start tag. Callers can specify an initial mode, last start tag and foreign-content flag. The local attribute checker alone cannot diagnose every malformed numeric reference or element-specific constraint.

Open work includes byte decoding, the rest of tree construction and tokenizer feedback, element content models, DOM, script execution, full serialization and rendering. A link to a section in the registry does not establish coverage of every rule in it.

## Which attribute survives?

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

[The proof](../../Impl/HtmlLean/Attributes.lean) uses `tokenKey_eq`. On well-spelled names, tokenization produces the key used by the author rule. In general U+0000 is replaced by U+FFFD. The raw names consisting of those two different scalars can collide. The [examples](../../examples/Html.lean) also show why the local spelling rule is insufficient by itself. A literal `<` passes that isolated rule but triggers an unexpected-character error in the tokenizer.

## Reproduction

~~~sh
bash tests/check.sh proofs
lake build htmlSuite
python3 -IB Interop/Html/compare.py
python3 tools/standards.py verify
python3 tools/html_snapshot.py /path/to/snapshot.html --index
~~~

The [comparison](../../Interop/Html/compare.py) downloads 13 [pinned html5lib tokenizer files][fixture] and verifies each SHA-256 digest. Nix supplies a directory of files named by suite ID via `WEBLIB_HTML_SUITES`. The [adapter](../../Interop/Html/Tokenizer.lean) feeds the entire input to Lean. It coalesces character runs and omits EOF. The comparison converts offsets to one-based lines and UTF-16 columns.

- Counting each initial state separately, 7,026 runs agree on tokens and ordered diagnostics including locations. This includes all 4,626 runs from the three reference files.
- In 16 runs of `test3.test`, an instruction such as `<?a a` ends prematurely. The tokens and error code agree. The [processing instruction data state][pi] reports the error at EOF while the fixture points to the first space. The comparison verifies these exact inputs and both locations and counts them separately.
- Four lone-surrogate cases fall outside Lean `Char`. The XML compatibility output suite `xmlViolation.test` is outside this comparison.

`verify` checks both the entity and DOCTYPE identifier tables against the [pinned edition](../standards/sources/html.json). With the same single-page file, `--index` lists 1,226 numbered headings and directly linked claim IDs as TSV. Use `--write` to regenerate both tables after verifying the snapshot digest.

[attrs]: https://html.spec.whatwg.org/commit-snapshots/a1476ddbbc67f1aab643300833a1d7c2ba9068d6/#attributes-2
[state]: https://html.spec.whatwg.org/commit-snapshots/a1476ddbbc67f1aab643300833a1d7c2ba9068d6/#attribute-name-state
[ascii]: https://infra.spec.whatwg.org/commit-snapshots/c2d734035beca82816ad108e94051b6b2047c539/#ascii-case-insensitive
[fixture]: https://github.com/html5lib/html5lib-tests/tree/c5495c539ca8a79c3c5107f5f14010bcff9a35d5/tokenizer
[spec]: https://html.spec.whatwg.org/commit-snapshots/a1476ddbbc67f1aab643300833a1d7c2ba9068d6/#syntax
[pi]: https://html.spec.whatwg.org/commit-snapshots/a1476ddbbc67f1aab643300833a1d7c2ba9068d6/#processing-instruction-data-state
