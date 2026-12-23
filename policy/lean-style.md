# Lean 4 coding, API and naming conventions

[Normative policies](README.md) · [日本語](lean-style.ja.md) · [Architecture and trust](trust.md) · [Porting guide](../docs/standards/porting.md) · [Choosing Lean types](../docs/standards/reuse.md)

Weblib aims for a coherent, reusable theorem library across dozens of Web standards. Follow these module, naming, documentation, representation and visibility rules—distinguishing `[Soundness Invariants]` enforced by the audit tools from `[Structural Heuristics]` that keep specifications readable and composable.

## Module layout and registration

| Layer | File layout | Lake & audit registration |
| --- | --- | --- |
| **Formal specifications (`Spec/`)** | `Spec/<Subject>.lean` (root entry module) and optional `Spec/<Subject>/*.lean` submodules | Add a `[[lean_lib]]` with `name = "<Subject>"` and `srcDir = "Spec"` in [`lakefile.toml`](../lakefile.toml), and `import <Subject>` in [`Weblib.lean`](../Weblib.lean) |
| **Decision procedures (`Decide/`)** | `Decide/<Subject>Decide.lean` (root entry module) and optional `Decide/<Subject>Decide/*.lean` submodules; shared utilities use a dedicated library (such as `Decide/JsonData/`) | Add a `[[lean_lib]]` with `name = "<Subject>Decide"` and `srcDir = "Decide"` in [`lakefile.toml`](../lakefile.toml), and `import <Subject>Decide` in [`WeblibDecide.lean`](../WeblibDecide.lean) (audited via [`tools/AuditAll.lean`](../tools/AuditAll.lean)) |
| **Umbrella theory entry (`Weblib.lean`)** | [`Weblib.lean`](../Weblib.lean) at repository root (`roots = []`, `globs = ["Weblib"]`) | Imports `Spec` theories only—MUST NOT import `Decide`, `examples` or `Interop`, and MUST NOT claim `Weblib.*` submodules so downstream consumers can use `Weblib.*` in their own projects |
| **Umbrella decision entry (`WeblibDecide.lean`)** | [`WeblibDecide.lean`](../WeblibDecide.lean) at repository root (`roots = []`, `globs = ["WeblibDecide"]`) | Imports `Weblib` and all `<Subject>Decide` libraries for downstream `#eval` consumers and `tools/AuditAll.lean` |
| **Examples (`examples/`)** | `examples/<Subject>.lean` or `examples/<Subject>/*.lean` | Checked automatically by `lake test -- proofs` (except `examples/Mathlib/`, which is isolated so default consumers need only Lean); sample applications refining `Spec` (such as `JsonRpcServer`) and CLI binaries register targets in `lakefile.toml` |
| **External comparisons (`Interop/`)** | `check.sh`, `peer.nix`, suite modules and generators under `Interop/<Subject>/` | Discovered automatically by [`tools/WeblibTest.lean`](../tools/WeblibTest.lean); Lean test drivers register `[[lean_exe]]` in `lakefile.toml` |

A subject MAY start with `Spec` alone. Each layer's audit entry point MUST reach all its modules, including files containing only imports. A missing module fails `lake test -- proofs` and prevents evidence generation.

## Namespaces and naming conventions

All namespaces, declarations and theorem names MUST use concise English identifiers:

- **`UpperCamelCase`** for namespaces (`namespace JsonPointer`), types, structures, inductive relations and propositional predicates (`Syntax`, `Valid`, `Step`, `Selects`, `Conforms`).
- Use `lowerCamelCase` for computable functions and decision procedures (`parse`, `decode`, `isValid`).
- For theorems, preserve the spelling of the subject and separate property words with underscores (`isValid_iff`, `selects_append_iff`, `request_unique`). Within a namespace, a short name such as `Selects.unique` can suffice.

Use Weblib's established vocabulary consistently across standards:

| Concept | Standard naming pattern | Concrete examples in Weblib |
| --- | --- | --- |
| Surface grammar or wire spelling | `Syntax`, `Shape`, `Grammatical`, `Wire` | `JsonPointer.Syntax`, `FullDate.Shape`, `JsonText.Grammatical` |
| Grammar derivation or reading | `Derives`, `Accepts`, `Reads`, `Compiles` | `Abnf.Derives`, `Abnf.Accepts`, `Abnf.Source.Reads` |
| Semantic or domain validity | `Valid` | `Utf8.Valid`, `FullDate.Valid` |
| Relational meaning or transition | `Represents`, `Selects`, `Resolves`, `Normalizes`, `Interprets`, `Advances`, `Judgment`, `Satisfies` | `FullDate.Represents`, `JsonPointer.Selects`, `Uri.Resolves`, `Sse.Interprets`, `Schema.Satisfies` |
| Application contract | `Conforms`, `Compliant`, `ExactParser`, `Implements` | `JsonSchema.Conforms`, `JsonRpc.Compliant`, `JsonText.ExactParser` |
| Computable boolean checker | `is<Concept>` or `validate` | `FullDate.isValid`, `JsonPointer.isPointer`, `Uuid.isUuid` |
| Computable transformation | `parse`, `parseBytes`, `decode`, `encode`, `render`, `normalize`, `feed`, `read` | `JsonPointer.encode`, `JsonText.parseBytes`, `Sse.Parser.feed` |
| Soundness & completeness bridge | `<fn>_iff` (`fn x = ... ↔ SpecRelation x ...`) | `FullDate.isValid_iff`, `Utf8.validate_iff`, `Sse.read_iff`, `Uri.resolve_iff` |
| Relational determinism | `<Relation>.unique` or `unique` | `JsonPointer.Selects.unique`, `FullDate.unique`, `Sse.Interprets.unique` |
| Profile / existential witness bridge | `<fn>_possible` (`(∃ profile, fn profile x = y) ↔ SpecRelation x y`) | `Http.Limits.release_possible`, `Http.ContentType.present_possible` |
| Algebraic & compositional laws | `*_roundtrip`, `*_append`, `*_chunks`, `*_invariant`, `equivalent_iff` | `fragment_roundtrip`, `selects_append_iff`, `chunk_invariant`, `Value.equivalent_iff` |

In `Decide/<Subject>Decide.lean`, open or extend the subject's primary namespace (for example `namespace Sse` or `namespace JsonText`) when providing decision procedures for `Spec/<Subject>.lean`, or use a dedicated sub-namespace when avoiding collisions.

## Docstrings and source citations

1. **Module header (`/-! ... -/`).** Every top-level `Spec/<Subject>.lean` and `Decide/<Subject>Decide.lean` module MUST begin with a module docstring stating:
   - the standard title, pinned edition and exact sections or clauses covered (for example `RFC 6901 §§3–7` or `RFC 3339 §§5.6–5.7`),
   - the primary entry definitions and theorems, and
   - deliberate scope boundaries (such as assuming already-decoded Unicode strings, excluding network transport or omitting resource bounds).
2. **Declaration docstrings (`/-- ... -/`).** Public specifications, non-obvious computable functions and key boundary theorems SHOULD carry `/-- ... -/` docstrings noting the governing clause (`§4`, `§7`), edge-case behavior (such as duplicate object members, trailing dashes, BOM handling or EOF truncation) and any representation assumptions.
3. **Normative modality.** Distinguish `MUST` / validity requirements from `SHOULD` recommendations and `MAY` implementation freedoms in both types and docstrings; never bake an optional recommendation into the base grammar predicate.

```lean
import JsonPointer

/-!
# JSON Pointer syntax
RFC 6901 (April 2013), §§3–4. `PointerExample.isPointer` checks syntax before lookup.
-/

namespace PointerExample

/-- RFC 6901 (April 2013), §§3–4. A reader checks a decoded string.
The empty string denotes the root. `/01` is valid even when array lookup would fail. -/
def isPointer (s : String) : Bool := JsonPointer.isPointer s

end PointerExample
```

## Type design and specification style

- **`[Structural Heuristic]` Never collapse distinctions made by the source clause.** Before choosing a Lean or `Std` type, test two inputs the clause distinguishes:
  - Keep `List (α × β)` rather than a deduplicating map (`Std.TreeMap` / `Lean.Json.obj`) at stages where key order or duplicate member names are observable (such as JSON syntax trees and JSON Pointer object steps).
  - Preserve the original URI port spelling, for example with [`Option String`](../Spec/Uri/Authority.lean). Distinguish an absent port, an empty port, `080` and `80`. Converting to `Nat` loses leading zeros. RFC 3986 §3.2.3 allows `65536`, so impose `UInt16` bounds only in endpoint or access policy decisions.
  - Preserve isolated UTF-16 surrogates in JSON string units until scalar decoding succeeds, and use `List.Perm` rather than `Set` or list equality when a protocol allows reordering while preserving multiplicity (such as JSON-RPC batch replies).
- **`[Structural Heuristic]` Separate syntax, semantics and policy.** Model surface grammar, semantic interpretation, normalization and application-level acceptance as distinct definitions connected by theorems rather than a single monolithic parser.
- **`[Soundness Invariant]` & `[Structural Heuristic]` Anchor definitions to protocol carriers; never encode prose as isolated flag formulas.** Every `Spec` definition cited in an inventory MUST belong to the document's `modules` (or transitive `uses`)—enforced mechanically—and constrain real protocol carriers (such as byte sequences, grammars, URI components, messages, headers or state transitions) rather than encoding prose as uninterpreted boolean-flag predicates (`(a b : Bool) → Prop`) or dummy unused parameters. Classify host UI, operational or administrative prose with `exclude` in the inventory instead of inventing tautological predicates or adding artificial flag fields to core structures.
- **`[Structural Heuristic]` Keep `Spec/` implementation-independent and preserve standard-permitted discretion.** State core obligations as inductive propositions or `Prop`-valued relations (`Selects`, `Resolves`, `Interprets`) so any conforming implementation can prove conformance. Where a standard leaves recipient recovery, ordering or extensions open, do NOT hard-code a single restrictive profile as the primary `Spec` relation. Parameterize `Decide/` over the choice (or quantify over choices via `*_possible` `↔` bridges), and place concrete opinionated applications that fix a single strategy (such as a sequential JSON-RPC server) in `examples/`. Standard-prescribed deterministic codecs (such as `Abnf.codec` or UTF-8 primitives) MAY live directly in `Spec/` alongside their `*_iff` theorems.
- **`[Soundness Invariant]` Bidirectional equivalence (`↔`) for `decisions`.** Every entry `(function, spec, iff)` in an inventory's `decisions` table MUST prove a kernel-verified `LHS ↔ RHS` theorem with no vacuous or disconnected `Prop` hypothesis, isolating `function` on one side and a pure-`Spec` predicate `spec` (containing zero `Decide/` constants) on the other. One-way implications (`→`) are rejected so a stricter decision procedure can never hide a loose `Spec` during `Interop` runs.

## Public API stability and `private` declarations

- **Compatibility across consumers.** Keep public declaration names, argument orders and top-level imports stable whenever possible. Before changing an existing `Spec` signature or semantics, run `lake exe progress dependents <id>`, inspect downstream imports across `Spec/`, `Decide/`, `examples/` and `Interop/`, and add or retain a distinguishing regression example in `examples/`.
- **Breaking changes.** Flag intentional breaks in the PR, explain the reason and show a before-and-after migration example. Update callers, documentation and inventory references together.
- **Visibility and evidence indexing (`private`).**
  - [`tools/WeblibAudit.lean`](../tools/WeblibAudit.lean) audits **every** reachable and module-local declaration—including `private` helpers—for disallowed transitive axioms.
  - However, `WeblibAudit.lean` **excludes `private` declarations (`!isPrivateName decl`) and `examples/` modules when writing the `WEBLIB_EVIDENCE` symbol index** consumed by `lake exe progress`.
  - Therefore, every declaration referenced in `standards/inventory/<id>.json` (`spec`, `decisions` or `divergences`) MUST be public in `Spec/` or `Decide/`, whereas internal proof steps, induction helpers and auxiliary definitions not intended for downstream consumers SHOULD be marked `private`.

## Compiler warnings and built-in linters

- [`lakefile.toml`](../lakefile.toml) enables `warningAsError = true` alongside Lean's built-in linters (`linter.unusedVariables`, `linter.unusedSimpArgs`, `linter.unnecessarySimpa`, `linter.redundantVisibility` and default deprecation/hygiene linters). All `Spec`, `Decide`, `examples`, `Interop` and `tools` targets MUST compile with zero warnings.
- Use [the shared script](../tools/run-lean.sh) for Interop generators and the bibliography check. `lake env` sets up the environment but does not pass Lake’s compiler options to `lean --run`. Keep non-default settings in the script in sync with `lakefile.toml`.
- `linter.missingDocs` is kept opt-in (`set_option linter.missingDocs true` per module when auditing API coverage) rather than globally enforced, so concise bridging lemmas and inductive constructors are not forced to carry redundant boilerplate comments while module headers (`/-! ... -/`) and non-obvious public contracts carry source-citing docstrings.
