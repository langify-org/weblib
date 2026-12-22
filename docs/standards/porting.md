# From a clause to Lean definitions and proofs

[Documentation](../README.md) · [Map](README.md) · [日本語](porting.ja.md) · [Review principles](../principles.md)

A JSON Pointer is a string identifying a value in a JSON document. For example, `/city` selects the member named `city` in an object. What `/01` selects depends on the document.

| Situation | Result | Rule |
| --- | --- | --- |
| Read `/01` as a pointer | Valid, with one key `01` | [§3 syntax](../../Spec/JsonPointer/Grammar.lean) |
| Apply it to `{"01":"A"}` | Selects `"A"` | [§4 object step](../../Spec/JsonPointer.lean) |
| Apply it to `["A","B"]` | No target. Array indices forbid the extra leading zero | [§4 array step](../../Spec/JsonPointer.lean) |

Rejecting `01` while reading the pointer would lose a valid object key. This gives us a reason to define syntax and selection separately.

## 1. When the text gives a grammar

[RFC 6901 §4](https://www.rfc-editor.org/rfc/rfc6901.html#section-4) uses ABNF to define an array index. It permits a single zero or a nonzero digit followed by any number of digits. The transcription lets us prove the distinction above.

```lean
import JsonPointer
open JsonPointer

example : Syntax "/01" := by
  rw [← isPointer_iff]
  decide +kernel

example : ¬ArrayIndex "01" := by
  rw [arrayIndex_iff]
  simp
```

Save the example as `PointerExample.lean` and run `lake lean PointerExample.lean`. To transcribe your own rule, follow the [ABNF tutorial](abnf.md).

For a claim about the source text, choose an edition and pass the original line endings to `Abnf.Source.read`. The `abnf%` notation adjusts indentation and line endings. It can elaborate an excerpt missing its final CRLF. See [examples contrasting the two editions](../../examples/Abnf.lean).

## 2. From syntax to selection

The first proof only needs a string. Use [`Step`](../../Spec/JsonPointer.lean) to state a separate result about traversal.

```lean
import JsonPointer
open JsonPointer

example (xs : List JsonText.Value) (child : JsonText.Value) :
    ¬Step (.arr xs) "01" child := by
  intro h
  have bad : ¬ArrayIndex "01" := by
    rw [arrayIndex_iff]
    simp
  exact bad h.1
```

A step `h` would include evidence `h.1` that `01` is an array index. This contradicts `bad` regardless of the array’s length or contents.

| Clause | Definition and proof | Boundary |
| --- | --- | --- |
| [§3](https://www.rfc-editor.org/rfc/rfc6901.html#section-3) | [`Syntax` and `syntax_iff`](../../Spec/JsonPointer/Grammar.lean) | A Unicode scalar string matches the grammar iff it encodes a list of keys |
| [§4](https://www.rfc-editor.org/rfc/rfc6901.html#section-4) | [`decode_iff`](../../Spec/JsonPointer/Token.lean) | Split on `/` and unescape each token once. `~01` becomes `~1` |
| §4 and [§7](https://www.rfc-editor.org/rfc/rfc6901.html#section-7) | `Step`, `Follows`, `Selects.unique`, `selects_append_iff` | Exactly one matching name in an object. A canonical in-bounds decimal index in an array. A dash selects no existing array element. Applications choose how to report errors |
| [§5](https://www.rfc-editor.org/rfc/rfc6901.html#section-5) and [Validation §7.3.7](https://json-schema.org/draft/2020-12/json-schema-validation#section-7.3.7) | `isPointer_iff` | Check decoded JSON string contents. No target has to exist. [URI fragment decoding in §6](../../Spec/JsonPointer/Fragment.lean) is a separate step |

### Reuse just the syntax in JSON Schema

```lean
import JsonPointer
import JsonSchema.Document.Vocabulary

example (provider : JsonSchema.Draft202012.Formats)
    (h : provider.lookup "json-pointer" = some JsonPointer.isPointer) :
    provider.Implements "json-pointer" JsonPointer.Syntax :=
  ⟨_, h, fun _ => JsonPointer.isPointer_iff⟩
```

The lookup hypothesis identifies the checker used by `provider`. The conclusion is agreement with `Syntax` for the `json-pointer` format. See the [format inventory](formats.md) for the other names.

## 3. Formalize an obligation written in prose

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

[Section 6](https://www.jsonrpc.org/specification#batch) permits reordering batch replies. Use [`List.Perm`](../../Spec/JsonRpc/Batch/Permutation.lean). A set would hide the loss of one of two identical replies.

Read normative words according to the cited edition. See [RFC 2119](https://www.rfc-editor.org/rfc/rfc2119.html) and [RFC 8174](https://www.rfc-editor.org/rfc/rfc8174.html). For MUST identify the actor and conditions. For MUST NOT name the forbidden observation. For SHOULD separate the recommendation from the treatment of exceptions. For MAY keep the allowed choice. Keep recommendations on unique JSON names and numeric RPC IDs outside the grammar.

## 4. Choosing types for other clauses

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

Keep theorems near their definitions and share rules that other subjects need. For instance, the [schema index](../../Spec/JsonSchema/Document/References.lean) uses [`JsonPointer.segment`](../../Spec/JsonPointer/Token.lean) to extend each path by one step.

## 5. Leave a review trail

1. Put the edition, clause, actor, input unit and observation by the definition.
2. Show two cases the definition must distinguish. Identify which claims are computations and which are theorems.
3. Expose the definitions and theorems clients need. For an implementation, check both acceptance and rejection.
4. Distinguish unresolved references, external rules and exhausted budgets from invalid inputs. Identify what a reviewer must check against the source.

### Publish a new module

For a standalone subject `Foo`, create `Spec/Foo.lean`. Register its library with `srcDir = "Spec"` in [`lakefile.toml`](../../lakefile.toml), add `import Foo` to [`Weblib.lean`](../../Weblib.lean) and run `lake test -- spec` from the root. If you add a reference implementation, import it in [`AuditAll.lean`](../../tools/AuditAll.lean) and run `lake test -- proofs`.
