# Contributing to Weblib

[Weblib](README.md) · [日本語](CONTRIBUTING.ja.md) · [Policies and review responsibilities](policy/README.md)

A contribution can start with one clause. Identify the edition and section, then add its definitions and theorems to `Spec`. Reference implementations and external comparisons are optional.

Read the [dependency, upstream and trust policy](policy/trust.md) and the [reuse review](docs/records/reuse.md) before adding definitions. Include relevant reuse decisions and [upstream candidates](docs/records/upstream.md) in the PR.

## Propose a target

Check the [selection policy](policy/scope.md) and [current targets](docs/progress/targets.md). If the edition is missing, propose it with a link to the source and a concrete question the specification would help answer. Give a pair of cases that a proof should distinguish and explain which other specifications it needs.

Follow the [list update procedure](policy/coverage.md#refresh-milestones). In the PR, distinguish new documents from existing IDs added to another collection. A target can be reviewed before any Lean code or inventory exists.

## Formalizing a clause

1. Identify the edition in the [target list](docs/progress/targets.md) and check its source. Look for [existing definitions](docs/standards/README.md) and consult the [citation survey](docs/standards/references.md) where available.
2. Follow the [Lean conventions](policy/lean-style.md) and [porting guide](docs/standards/porting.md) to select contrasting examples and [choose suitable Lean types](docs/standards/reuse.md).
3. For ABNF rules, [derive types and parsers from the grammar](docs/standards/abnf.md).

For shared rules, run `python3 tools/progress dependents rfc5234` with the document ID you changed. It shows one shortest path to each consumer recorded in `uses` or `sourceRefs`, including indirect consumers. Check actual imports too. Keep a distinguishing case in `examples/` so the regular proof run checks the public API. When two editions differ, try that case under both.

## Record coverage

Find the [target document](docs/progress/targets.md) and follow the [inventory rules](policy/coverage.md). Record unmodeled obligations alongside the Lean declarations. Link each proved operation to its contract, function and theorem. Attach observed conditions to the requirements tested by [differential PBT](policy/interop.md). Describe remaining gaps and changes to the denominator in the review.

For a large document, name the reviewed sections and mark the rest pending. [HTML](docs/progress/whatwg-html.md#scopes) shows how to report SSE within its parent document. Pin any referenced algorithms and check excerpts with `python3 tools/progress verify`. A new view of the same sections adds no credit.

Identify which results come from existing implementations and which from independent models. For a disagreement, preserve the smallest reproducer, check the clause, and document the scope of any alternative comparison.

Run `python3 tools/progress lint` for a quick structural check. Use `nix develop -c python3 tools/progress write` to regenerate both READMEs and the detailed reports. Include the generated changes. [Parallel assignments](AGENTS.md) can share one regeneration after integration.

## Review and verification

1. **Read the source.** Check the edition, clause and strength of each requirement. For example, [JSON](docs/json/README.md) recommends unique names and receivers can differ in how they handle duplicates.
2. **Read the theorem type.** Identify hypotheses and excluded inputs. Look for independent contracts such as [Ping](examples/JsonRpc/Ping.lean).
3. **Trace the executable.** Locate the exact function from the theorem. Check surrounding conversions, external I/O, compilation and runtime behavior separately.

Inspect the definition, theorem type and axiom dependencies from the repository root.

```sh
lake build JsonSchemaLean
lake env lean --stdin <<'LEAN'
import JsonSchemaLean
#print JsonSchema.Conforms
#check JsonSchema.Schema.validate_conforms
#print axioms JsonSchema.Schema.validate_conforms
LEAN
```

- `lake test -- spec` audits [Weblib](Weblib.lean) and each Spec module. They may import the specifications, bundled `Init`, `Std` and `Lean` modules, and external modules [reviewed for Spec](policy/lean.json).
- `lake test -- proofs` adds Impl and Greeting to the [audit](tools/AuditAll.lean). It also checks the examples except for the optional Mathlib connection.

Both commands [audit transitive axiom dependencies](tools/WeblibAudit.lean), allowing only `propext`, `Classical.choice` and `Quot.sound`. Lean’s kernel checks proofs relative to definitions. Reviewers judge how faithfully those definitions capture the source text.

## Check a local checkout

Run these commands at the repository root. The first two need only Lean 4.37.1. The Nix commands target Linux. See [Interop](Interop/README.md) for external tools and datasets.

| Goal | Command |
| --- | --- |
| Check specifications and theorems | `lake test -- spec` |
| Also check implementations and examples except the optional Mathlib bridge | `lake test -- proofs` |
| Check package sources, pins and reviews with Python 3.11+ | `python3 tools/policy/check.py` |
| Enter a shell for specifications alone | `nix develop .#spec` |
| Save a table of external comparisons | `nix run .#coverage > coverage.md` |
| Run everything from an isolated specification build to interop | `nix flake check` |

<details>
<summary>Updating Lean in the development environment</summary>

Update [`lean-toolchain`](lean-toolchain) and the `lean-nixpkgs` revision in [`flake.nix`](flake.nix) together. Run `nix flake lock`, enter the new development shell and run `lake clean` once before checking the build.

</details>

## Contribution terms

Unless explicitly stated otherwise, original contributions intentionally submitted for inclusion in Weblib are under [Apache License 2.0, section 5](LICENSE). Check your authority to contribute and flag different terms before submission.

When copying or adapting grammars, examples or test data, [review the source terms](policy/trust.md#source-material-and-third-party-rights). Record the source, revision, location, modifications and required notices. Update the relevant [inventory](policy/coverage.md) and [third-party notices](THIRD_PARTY_NOTICES.md).
