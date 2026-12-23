# Derive a type and parser from ABNF

[Documentation](../README.md) · [Porting guide](porting.md) · [日本語](abnf.ja.md) · [Grammar definitions](../../Spec/Abnf.lean)

RFC 6901 §4 permits the array indices `0` and `10` and excludes `01`. It states this rule in ABNF, a notation for grammars. Weblib uses one grammar for three tasks.

| Goal | Tool | Scope |
| --- | --- | --- |
| Prove a claim about one input | `prove_abnf` | Works with recursion. Search can be inconclusive |
| Parse a typed syntax value | `codec` | Reachable references expand finitely |
| Decide membership for every input | `check` | Prove a sufficient expansion bound with `Covered` |

[License for the RFC 6901 code](../../THIRD_PARTY_NOTICES.md#rfc-6901)

## 1. Transcribe the rule and check two examples

The examples use the array index from [RFC 6901 §4](https://www.rfc-editor.org/rfc/rfc6901.html#section-4). Save each code block in a separate file and run `lake lean FileName.lean` from the repository root.

```lean
import Abnf.Notation
import Abnf.Witness
open Abnf

def grammar : Grammar := abnf% r#"
  array-index = %x30 / ( %x31-39 *(%x30-39) )
"#

example : Accepts grammar "array-index" ("10".toList.map Char.toNat) := by
  prove_abnf

example : ¬Accepts grammar "array-index" ("01".toList.map Char.toNat) := by
  prove_abnf
```

In the first rule, `%x30` is the code for `0` and `%x31-39` covers `1` through `9`. The slash separates alternatives. The star repeats the following element zero or more times.

- **Transcription.** [`abnf%`](../../Spec/Abnf/Notation.lean) elaborates a block into ordinary data. Inspect the result with `#print grammar`. Remove page breaks, headers and surrounding prose. Common indentation is removed. Additional indentation marks continuations.
- **Terminals.** [`Derives`](../../Spec/Abnf.lean) relates an expression to a `List Nat`. Use `Char.toNat` for character codes or read the octets of a `ByteArray`. The character `京` is one scalar and three UTF-8 octets. [`Matches`](../../Spec/Abnf/Characters.lean) supports proofs about characters.
- **Evidence.** [`prove_abnf`](../../Spec/Abnf/Witness.lean) handles both membership and nonmembership. The default search depth is 16. Change it with `prove_abnf 24`. The specification has no such bound.
- **Letter case.** ABNF string literals ignore ASCII case by default. `%s` selects exact case. Replacing the numeric sequence for `true` in RFC 8259 §3 with `"true"` would accidentally accept `TRUE`.

### Proving rejection with bounded search

The search has two ways to treat branches cut off at the depth bound. Each can certify one kind of answer.

| Goal | Assumption at the bound | Conclusion |
| --- | --- | --- |
| Membership | No derivations are possible | If we can still consume the whole word, a real derivation exists (`witness`) |
| Nonmembership | Any prefix, even an empty one, can be consumed | If we still cannot consume the whole word, there is no derivation (`reject`) |

When neither proof succeeds, the question stays open. Every finite derivation can be found at some depth (`derives_iff`). Conversely [`x = x`](../../examples/Abnf.lean) has no finite derivations, yet the overestimate retains the empty word at every depth. Such cases call for induction or a characterization such as `arrayIndex_iff`.

## 2. Derive a type, parser and printer

Use the same rule directly from the [JSON Pointer grammar](../../Spec/JsonPointer/Grammar.lean). An index is either a single `0` or a nonzero leading digit followed by more digits, possibly none. The type exposes those two cases.

```lean
import Abnf.Codec
import JsonPointer.Grammar
open Abnf

def index := codec JsonPointer.grammar "array-index"

example : index.Value = Sum (Codec.Terminal 48 48)
    (Codec.Terminal 49 57 × List (Codec.Terminal 48 57)) := rfl

example (w) : (index.parse w).isSome ↔ Accepts JsonPointer.grammar "array-index" w :=
  index.parse_iff

example (w v) (h : index.parse w = some v) : index.render v = w :=
  index.render_parse h

#eval (index.parse [49, 48]).map index.render  -- some [49, 48]
#eval (index.parse [48, 49]).isSome           -- false
```

[`codec`](../../Spec/Abnf/Codec.lean) interprets the grammar inside Lean. The `rfl` proof checks that the derived type reduces to the one written out by hand.

| ABNF | Lean type |
| --- | --- |
| Empty word, numeric range | `Unit`, `Terminal lo hi` (a natural number with bounds) |
| `a / b`, `a b` | `Sum A B`, `A × B` |
| `[a]`, `*a`, `4a` | `Option A`, `List A`, `Vector A 4` |
| Other repetitions | [`Series`](../../Spec/Abnf/Codec/Repetition.lean), a list with evidence about its length |
| Reference | The type of the referenced production |

Each [`Codec`](../../Spec/Abnf/Codec/Basic.lean) constructor combines the type, printer, prefix parser and proofs. Three consequences carry over to every rule.

- `parse_iff` characterizes the accepted language. `render_iff` says that the printer's image is exactly that language.
- `render_parse` recovers the original input, including letter case.
- The converse `parse_render` needs an injective printer. In `%x41 / %x41` either branch prints the same word. The parser keeps competing prefixes for concatenation and chooses the first complete reading. Its order implies no priority in the standard.

### Interpreting a syntax value

The [date definition](../../Spec/FullDate.lean) proves that field widths determine a unique split and passes three vectors to the calendar rules. The grammatical word `2025-02-29` denotes no date. [JSON Pointer](../../Spec/JsonPointer/Derived.lean) interprets branches as characters. For every Lean string, `Derived.agree` proves equality with the existing decoder, including rejections and the exact sequence of keys.

### Construction and parsing failures

Reachable references must expand finitely. A missing rule or reachable cycle causes `codec?` to return `none` at construction time. Once constructed, `parse` returns `none` exactly on invalid inputs. There is no fixed limit on unbounded repetitions. Ambiguous grammars can have very many candidates. The proofs give no resource bounds for untrusted input.

### Read repetitions on the original alphabet

[`Derives.seq_map_iff` and `Derives.rep_map_iff`](../../Spec/Abnf.lean) take an encoding into terminal numbers and return splits of the original input. Given a relation for the reading of one occurrence, `Derives.repeats_iff` relates the bounds to a list of readings. That relation can be ambiguous or admit the empty word. Use `Repeats.spells` to characterize the input as a concatenation of valid element spellings.

In the [empty-word example](../../examples/Abnf.lean), a positive minimum still permits repetitions of just the empty word. The same results apply to octets in [UTF-8](../../Spec/Utf8.lean) and to characters in [JSON Pointer](../../Spec/JsonPointer/Grammar.lean). The [HTTP list extension](../../Spec/Http/ListGrammar.lean) then adds sender restrictions on empty members and a separate count on receipt.

## 3. Decide membership for all inputs

When the reachable references expand finitely, a proof about the grammar suffices for all words. Try [RFC 3986 §3.2.3](https://www.rfc-editor.org/rfc/rfc3986.html#section-3.2.3).

```lean
import Abnf.Notation
import Abnf.Decision
open Abnf

def port : Grammar := abnf% "port = *DIGIT"
theorem covered : Covered port "port" 8 := by decide +kernel

example (word : List Nat) :
    check port "port" 8 covered word = true ↔ Accepts port "port" word :=
  check_iff
```

Here 8 bounds grammar expansion. In `prove_abnf 8` it would bound search on an individual example. Prove `Covered` once per rule. An insufficient expansion budget fails that proof. On success [`bound`](../../Spec/Abnf/Decision.lean) computes sufficient search depth from input length and `check_iff` establishes both directions for **all words**.

The body of a repetition may derive the empty word. Once its minimum count is satisfied, further empty occurrences can be dropped. Each remaining occurrence consumes a terminal, giving a bound from the minimum count and input length. For recursive references beyond finite expansion, `Derives` and `prove_abnf` still apply.

[The URI grammar](../../Spec/Uri/Grammar.lean) uses this method. [`excludes_sound`](../../Spec/Abnf/Alphabet.lean) also uses the grammar to prove that `#` never occurs in an `absolute-URI`. Continue to [the schema location example](addresses.md).

[ASCII decimal digits](../../Spec/Abnf/Decimal.lean) illustrate how to share just the common part. A URI port can be empty (`*DIGIT`). A [retry delay](sse.md) needs at least one digit and permits leading zeros. An array index in JSON Pointer permits a leading zero only for the single digit `0`. The same value calculation can serve all three.

## Strict sources and excerpts

The [source grammar](../../Spec/Abnf/Source/Syntax.lean) models [RFC 5234 §4](https://www.rfc-editor.org/rfc/rfc5234.html#section-4). Select `.rfc7405` for the [updated literal syntax](https://www.rfc-editor.org/rfc/rfc7405.html). For example, a CRLF-terminated `x = %s"A"` is valid only in the updated edition and matches only uppercase A. Plain literals and `%i` ignore ASCII case independently at each position.

| Entry point | Guarantee |
| --- | --- |
| [Source.read](../../Spec/Abnf/Source.lean) | `read_iff` identifies list membership with `Reads` on the entire input. At least one line is required, including a final CRLF. Blank and comment lines add no definitions |
| [Source.compile](../../Decide/AbnfDecide.lean) | `compile_iff` relates the results to `Compiles` with initial bindings, ordered definitions, `=/` and core defaults. Closed blocks reject unbound names, duplicate definitions and descending bounds |
| [abnf%](../../Spec/Abnf/Notation.lean) | Starts with an empty environment. `Reader.read_sound` certifies the selected expansion **after** common indentation removal and newline repair |

A prose value such as `<date as text>` produces an external reference with the brackets retained. The host can supply an expression under that key in the initial environment. Reading the notation requires no such interpretation.

The [completeness argument](../../Spec/Abnf/Source/Form.lean) uses the delimiters around every nested expression. The input length bounds nesting in the source, independently of recursion in the grammar it describes. Review transcription and excerpt selection separately. See the [Appendix B.1 cross-check](../../examples/Abnf.lean) and the [Python comparison](../../Interop/README.md).

Prior work includes [Coglio's formalization of ABNF and verified parser](https://alessandrocoglio.info/vstte-2018.pdf) and [ACL2's defgrammar](https://github.com/acl2/acl2/blob/27780f131da24df83524306f75f92d671f8adacc/books/projects/abnf/grammar-definer/defgrammar-doc.lisp).
