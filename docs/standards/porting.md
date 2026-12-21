# From a clause to Lean

[Map](README.md) · [日本語](porting.ja.md) · [Review principles](../principles.md)

Start with one clause and ask **which observation distinguishes a correct reading from a mistake**. The string `/01` is a valid JSON Pointer. It can select the member named `01` in an object. It cannot select an array element. These are three different propositions.

## 1. Choose a type from the question

| What the clause specifies | First Lean definition | First property to check |
| --- | --- | --- |
| Words given by ABNF | `Abnf.Accepts g rule word` | A short derivation and a near miss |
| Fields that always coexist | `structure` | Construction and projections |
| Exclusive cases such as a call and a notification | `inductive` | Exhaustiveness and disjointness |
| A constraint on values such as dates or indices | `Valid : α → Prop` or `{x // Valid x}` to carry the proof | Both sides of a boundary |
| How a spelling denotes a value | `Denotes : Text → α → Prop` | Uniqueness and representability |
| A step that depends on context | `Step : State → Input → State → Prop` | Preconditions and failure |
| Repeated steps or recursive references | Finite derivations in an `inductive … : … → Prop` | Composition, termination hypotheses and absence of a derivation |
| Several permissible replies | `Permitted : Request → Reply → Prop` | Invariance under the choices the standard allows |
| A check delegated to another standard | A separate `Meaning : α → Prop` and `∀ a, test a = true ↔ Meaning a` | Agreement across implementations |

Keep small theorems near their definitions. Extract a shared rule when another chapter needs it. For example the [schema index](../../JsonSchema/Document/References.lean) only needs [escaping for one key](../../JsonPointer/Token.lean).

## 2. When there is ABNF

Run `lake build Weblib Abnf.Notation Abnf.Decision` with Lean 4.37.1. This block runs on its own with `lake env lean --stdin`. The array index comes from [RFC 6901 §4](https://www.rfc-editor.org/rfc/rfc6901.html#section-4).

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

- **Transcription.** [`abnf%`](../../Abnf/Notation.lean) elaborates a block into ordinary data. Inspect the result with `#print grammar`. Remove page breaks, headers and surrounding prose. Common indentation is removed. Additional indentation marks continuations.
- **Terminals.** [`Derives`](../../Abnf.lean) relates an expression to a `List Nat`. Use `Char.toNat` for character codes or read the octets of a `ByteArray`. The character `京` is one scalar and three UTF-8 octets. [`Matches`](../../Abnf/Characters.lean) supports proofs about characters.
- **Evidence.** [`prove_abnf`](../../Abnf/Witness.lean) handles both membership and nonmembership. The default search depth is 16. Change it with `prove_abnf 24`. The specification has no such bound.
- **Surrounding text.** ABNF string literals ignore ASCII case by default. `%s` selects exact case. Replacing the numeric sequence for `true` in RFC 8259 §3 with `"true"` would accidentally accept `TRUE`.

The reader handles [RFC 5234 §§2–4](https://www.rfc-editor.org/rfc/rfc5234.html#section-2) and [RFC 7405](https://www.rfc-editor.org/rfc/rfc7405.html) rule names, forward and recursive references, alternatives, concatenation, groups, options, repeats, numeric sequences and ranges, literals, comments and `=/` in one block. It supplies referenced core rules from Appendix B.1. Unresolved names, duplicates, descending ranges and `<prose-val>` fail at elaboration. Include external rules in the block or compose separate predicates. HTTP's `#` extension requires its own interpretation.

**How can it prove rejection?** Give branches cut off at the depth bound two extreme interpretations in the same search.

| Goal | Assumption at the bound | Conclusion |
| --- | --- | --- |
| Membership | No derivations are possible | If we can still consume the whole word, a real derivation exists (`witness`) |
| Nonmembership | Any prefix, even an empty one, can be consumed | If we still cannot consume the whole word, there is no derivation (`reject`) |

When neither proof succeeds, the question stays open. Every finite derivation can be found at some depth (`derives_iff`). Conversely [`x = x`](../../tests/Abnf.lean) has no finite derivations, yet the overestimate retains the empty word at every depth. Such cases call for induction or a characterization such as `arrayIndex_iff`.

**Trust boundary.** We have no proof that the reader transcribes the source correctly. The kernel checks theorems about the elaborated grammar. [Tests](../../tests/Abnf.lean) compare selected expansions against independently written trees by `rfl`. Search retains all alternatives and can be expensive with ambiguity or repetitions of nullable expressions. Prior work includes [Coglio's formalization of ABNF and verified parser](https://alessandrocoglio.info/vstte-2018.pdf) and [ACL2's defgrammar](https://acl2.org/doc/index-seo.php?xkey=ABNF____ABNF).

### Decide membership for all inputs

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

Here 8 bounds grammar expansion. In `prove_abnf 8` it would bound search on an individual example. Prove `Covered` once per rule. An insufficient expansion budget fails that proof. On success [`bound`](../../Abnf/Decision.lean) computes sufficient search depth from input length and `check_iff` establishes both directions for **all words**.

The body of a repetition may derive the empty word. Once its minimum count is satisfied, further empty occurrences can be dropped. Each remaining occurrence consumes a terminal, giving a bound from the minimum count and input length. For recursive references beyond finite expansion, `Derives` and `prove_abnf` still apply.

[The URI grammar](../../Uri/Grammar.lean) uses this method. [`excludes_sound`](../../Abnf/Alphabet.lean) also uses the grammar to prove that `#` never occurs in an `absolute-URI`. Continue to [the schema location example](addresses.md).

## 3. When there is only prose

[JSON-RPC §4.1](https://www.jsonrpc.org/specification#notification) gives a condition for recognizing a notification and an obligation on the server. The first `none` below means a missing member. The second means silence. In contrast `some .null` is a present value.

```lean
import JsonRpc
open JsonRpc

example (input : Spec.request j (.notification c)) :
    member? j "id" = none := input.2

example (serverOk : Compliant api server)
    (input : Spec.request j (.notification c)) :
    server (some j) = none :=
  serverOk.notification_silent input
```

[Section 6](https://www.jsonrpc.org/specification#batch) permits reordering batch replies. Use [`List.Perm`](../../JsonRpc/Batch/Permutation.lean). A set would hide the loss of one of two identical replies. **Use the first counterexample to choose the definition.**

Read normative words according to the cited edition. See [RFC 2119](https://www.rfc-editor.org/rfc/rfc2119.html) and [RFC 8174](https://www.rfc-editor.org/rfc/rfc8174.html). For MUST identify the actor and conditions. For MUST NOT name the forbidden observation. For SHOULD separate the recommendation from the treatment of exceptions. For MAY keep the allowed choice. Keep recommendations on unique JSON names and numeric RPC IDs outside the grammar.

## 4. Join grammar and prose

[JSON Pointer](../../JsonPointer.lean) exercises both in the same standard.

| Clause | Definition and proof | Boundary |
| --- | --- | --- |
| [§3](https://www.rfc-editor.org/rfc/rfc6901.html#section-3) | [`Syntax` and `syntax_iff`](../../JsonPointer/Grammar.lean) | A Unicode scalar string matches the grammar iff it encodes a list of keys |
| [§4](https://www.rfc-editor.org/rfc/rfc6901.html#section-4) | [`decode_iff`](../../JsonPointer/Token.lean) | Split on `/` and unescape each token once. `~01` becomes `~1` |
| §4 and [§7](https://www.rfc-editor.org/rfc/rfc6901.html#section-7) | `Step`, `Follows`, `Selects.unique`, `selects_append_iff` | Exactly one matching name in an object. A canonical in-bounds decimal index in an array. A dash selects no existing array element. Applications choose how to report errors |
| [§5](https://www.rfc-editor.org/rfc/rfc6901.html#section-5) and [Validation §7.3.7](https://json-schema.org/draft/2020-12/json-schema-validation#section-7.3.7) | `isPointer_iff` | Check decoded JSON string contents. No target has to exist. [URI fragment decoding in §6](../../JsonPointer/Fragment.lean) is a separate step |

```lean
import JsonPointer
import JsonSchema.Document.Vocabulary

example (provider : JsonSchema.Draft202012.Formats)
    (h : provider.lookup "json-pointer" = some JsonPointer.isPointer) :
    provider.Implements "json-pointer" JsonPointer.Syntax :=
  ⟨_, h, fun _ => JsonPointer.isPointer_iff⟩
```

The example proves a property of a single format given a lookup equation. [Three formats](../../JsonSchema/Formats.lean) share this structure. We have no complete provider for all 19 formats. In [the date example](../../examples/Porting/Date.lean) two words pass the same grammar and only the calendar distinguishes them.

## 5. Leave a review trail

1. Put the edition, clause, actor, input unit and observation by the definition.
2. Show two cases the definition must distinguish. Identify which claims are computations and which are theorems.
3. Expose the definitions and theorems clients need. For an implementation, check both acceptance and rejection.
4. Distinguish unresolved references, external rules and exhausted budgets from invalid inputs. Identify what a reviewer must check against the source.
