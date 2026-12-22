# Lean 4 modules, names and public APIs

[Policies](README.md) · [日本語](lean-style.ja.md) · [Trust and imports](trust.md) · [Porting tutorial](../docs/standards/porting.md)

## Publish a module

Use a PascalCase subject name and a matching namespace. Keep definitions and their basic theorems together. Split larger subjects into focused modules such as `Spec/JsonPointer/Grammar.lean` and import them from a public entry point.

| New subject | Files and registration | Verification |
| --- | --- | --- |
| Specification | Add `Spec/<Subject>.lean` and a `[[lean_lib]]` named `<Subject>` with `srcDir = "Spec"` in [lakefile.toml](../lakefile.toml). Import `<Subject>` in [Weblib.lean](../Weblib.lean) | `lake test -- spec` |
| Reference implementation | Add `Impl/<Subject>Lean.lean` and a `[[lean_lib]]` named `<Subject>Lean` with `srcDir = "Impl"`. Import `<Subject>Lean` in [AuditAll.lean](../tools/AuditAll.lean) | `lake test -- proofs` |

Every Spec and Impl module MUST be reachable through its audit entry point, including files that only import other modules. For a new submodule in an existing library, import it from a module already reachable through that entry point. Keep Impl out of `Weblib.lean`. A subject may start with Spec alone.

## Preserve distinctions in the source

- Choose two cases the clause distinguishes. Check the [reuse review](../docs/records/reuse.md) and compare hypotheses before choosing a representation. Preserve the input unit, order, multiplicity and spelling whenever the source observes them. For example, [`/01`](../docs/standards/porting.md) can select an object member. Converting the token to a number during parsing loses that key.
- Separate syntax, interpretation and application policy. Use a relation in `Prop` for permitted outcomes and a function for an executable choice. Distinguish rejection, missing information and exhausted resources. For a checker, establish both acceptance and rejection before claiming equivalence.
- For stateful protocols, specify actors, initial state, transitions, visible events and recorded history. State assumptions about ordering, concurrency, storage, time, transport and external cryptographic operations where relevant. A security claim MUST identify the threat model. Applying a sequential proof to concurrent requests requires a separate argument. See [protocols with state](../docs/principles.md#protocols-with-state).

## Name and document the API

Follow the subject’s vocabulary. New declarations SHOULD use these names when the meanings match.

| Role | Convention and examples |
| --- | --- |
| Propositions | `Syntax` for grammatical form, `Valid` for validity, `Derives` for derivations and `Conforms` for a contract on an implementation |
| Functions | Lower camel case. Use `is*` for Boolean checks, `parse` for reading syntax, `decode` and `encode` for representation changes |
| Theorems | `*_iff` for equivalence, `*_unique` for uniqueness, `*_conforms` for conformance and `*_roundtrip` for a round trip. State the direction in the type |

Place a `/-!` module comment with a `#` title near the top, after imports. Identify the standard, edition, sections and scope. Place a `/-- … -/` docstring immediately before each new public declaration. For a clause, cite the edition and section, actor, input unit, observable result and relevant boundary or exception. For derived results, name the contract, assumptions and limits. Keep [required notices](trust.md#source-material-and-third-party-rights) intact.

```lean
import JsonPointer

/-!
# JSON Pointer syntax
RFC 6901 (April 2013), §§3–4. This example checks syntax before lookup.
-/

namespace PointerExample

/-- RFC 6901 (April 2013), §§3–4. A reader checks a decoded string.
The empty string denotes the root. `/01` is valid even when array lookup would fail. -/
def isPointer (s : String) : Bool := JsonPointer.isPointer s

end PointerExample
```

## Change a public API

Preserve existing imports, qualified names, types and behavior. For an intentional breaking change, flag the break in the PR, explain why it is needed, give a migration example and update callers, documentation and [inventory evidence](coverage.md#record-format). Check a distinguishing case through each affected public API in [examples](../examples/README.md).

Use `private` for implementation details. The [audit](../tools/WeblibAudit.lean) checks their axiom dependencies too. Only the full audit can emit the evidence index. It includes non-private Spec and Impl declarations with source ranges and omits `Weblib` and `Greeting`. Keep evidence public and cite fully qualified names. A conformance theorem’s type MUST mention both the function and its Spec contract.
