# Dependencies, upstream contributions and trust

[Weblib](../README.md) · [日本語](README.ja.md) · [Reuse review](reuse.md) · [Upstream candidates](upstream.md) · [Reviewed packages](lean.json)

Weblib builds on existing Lean definitions and proofs. We contribute results that generalize beyond Web standards to the projects that can best maintain them. **Spec can use Mathlib, CSLib and other reviewed libraries.** Each review covers a repository, a commit, its purpose and the modules that Weblib imports directly.

## Choose a dependency

1. **Check meaning.** Pick two inputs the clause distinguishes. Can the proposed representation preserve that distinction? The URI port grammar admits `65536`, so converting to `UInt16` during parsing loses information. See [choosing Lean types](../docs/standards/reuse.md).
2. **Look for reuse.** Search Weblib and the bundled Init, Std and Lean libraries. Compare relevant modules in Mathlib, CSLib, Batteries and other projects. Reuse a matching definition or prove a bridge between representations. If a local definition remains useful, record a distinguishing example or the cost of adopting an alternative.
3. **Review the source and cost.** Start with `leanprover` and `leanprover-community`. For every project, examine maintainers, recent maintenance, Lean compatibility, licensing, code being introduced, transitive dependencies, build time and impact on consumers. For other organizations, also document the choice and an exit plan. Defer adoption when maintenance or rights remain unclear.
4. **Limit the scope.** Import the smallest useful modules. Keep test and documentation dependencies separate from ordinary consumers. An [optional Mathlib bridge](../examples/Mathlib/Language.lean) can live in a separate environment.

| Consumer | Allowed direct imports |
| --- | --- |
| `Spec/` and `Weblib.lean` | Spec, bundled modules and the exact modules reviewed for `spec` |
| `Impl/` | Spec, Impl, bundled modules and the exact modules reviewed for `impl` |
| `Interop/`, examples and development tools | Relevant layers and reviewed dependencies. Pin external runtimes and datasets in [Nix](../flake.nix). Document their purpose and replay in [Interop](../Interop/README.md) |

Keep Spec independently checkable with Impl, examples and tests removed. Keep comparison code out of Impl. Preserve these boundaries through re-exports.

## Add, update or remove a Lake dependency

The build currently supports GitHub repositories with the package at the root and standard Lake build directories. Extend validation and Nix acquisition together for other layouts.

1. Review the source and any code that runs during the build. Add a `[[require]]` entry to the root [lakefile.toml](../lakefile.toml) with `name`, an HTTPS `git` URL and a full 40-digit commit in `rev`. Run `lake --keep-toolchain update <name>` from the repository root. Inspect the entire [lockfile](../lake-manifest.json) diff.
2. Record one entry per direct and transitive dependency in [lean.json](lean.json). Use the directory name (`test-dep`) even when Lake writes `«test-dep»` in the lock. Use the resolved commit for each `rev`, even when an upstream dependency requested a tag or branch. Obtain the unpacked source hash below and check the source against the reviewed revision.
3. List fully qualified direct imports separately in `spec` and `impl`. Leave both lists empty for transitive dependencies. Promote a package to a direct dependency before importing it. On upgrades review changed hypotheses, public APIs, licenses and transitive dependencies again. Remove obsolete permissions and records when dropping a dependency.
4. Run the checks below. Ask a Weblib reviewer to confirm provenance, scope and the trade-off in the PR. Adding an entry yourself does not establish that the dependency is trustworthy. For a rollback revert the code, configuration, lock and review records together.

```sh
nix store prefetch-file --unpack --json "https://github.com/$repo/archive/$rev.tar.gz"
```

This example comes from an [isolated trial](reuse.md). See [lean.json](lean.json) for the active list.

```json
[
  {
    "name": "batteries",
    "repo": "leanprover-community/batteries",
    "rev": "18769424d1fbdc9c879be31a1c59d2f3aa5622b1",
    "hash": "sha256-RcvfaoaxNUn7035cHFZoydut+fl83Lu8GOi8XIpcieY=",
    "license": "Apache-2.0",
    "reason": "Use List.isSome_mapM in JsonText.Model.defined",
    "spec": [
      "Batteries.Data.List.Lemmas"
    ],
    "impl": []
  }
]
```

## Source material and third-party rights

[Apache-2.0](../LICENSE) covers Weblib's original work. Distinguish independently written models from copied or adapted grammars, tables and examples. Check the publisher, edition and terms for each part. Keep required notices in source and distributions. Defer copying material when its origin or permissions are unclear.

For example, the IETF lists [ABNF definitions](https://trustee.ietf.org/documents/trust-legal-provisions/code-components-list-3/) as code. Check the [publication date and terms](https://www.ietf-ipm.org/faq/) for each edition, as in [RFC 5234](../docs/progress/rfc5234.md) and [RFC 6901](../docs/progress/rfc6901.md). Review prose and other publishers' material under their own terms.

Recheck licenses when changing test sources or revisions and update the [third-party notices](../THIRD_PARTY_NOTICES.md#external-test-data). Include the license and applicable notices when redistributing Weblib.

## Contribute upstream

- Consider [Mathlib](https://leanprover-community.github.io/contribute/index.html) for mathematics, [CSLib](https://github.com/leanprover/cslib/blob/main/CONTRIBUTING.md) for formal languages and computer science, [Lean and Std](https://github.com/leanprover/lean4) or [Batteries](https://github.com/leanprover-community/batteries) for general data structure lemmas, and [Plausible](https://github.com/leanprover-community/plausible) for generators and shrinkers. Keep editions, interpretations, conformance and interop decisions in Weblib.
- Check the current upstream source and open proposals. Record consumers, the general statement, a proposed home, differences from existing work and the next check in the [candidate list](upstream.md). Remove RFC types from the general part and try a proof with minimal imports and a small example.
- Before publishing, check provenance, licenses, authority to contribute and the recipient's contribution guidelines. Agents need an explicit request to post externally. Weblib work can continue while upstream considers the proposal.
- Link the submission and record the decision. After acceptance, review a compatible release using the same dependency procedure, migrate consumers and then remove duplicates. For a deferral, record the reason and when to revisit it.

## Trust and verification

```sh
python3 tools/policy/check.py
lake test -- spec
lake test -- proofs
nix flake check -L --no-update-lock-file
```

- The [package check](../tools/policy/check.py) uses Python 3.11+ to compare configuration, lock and reviews offline. Run it in a checkout without local Lake overrides. Nix fetches sources by hash and gives Lake local copies only during the build. The fetch name includes the repository and full revision so a changed revision cannot reuse the old store path with a stale hash. Pin CI actions to commits and review tool and fixture changes.
- The [Lean audit](../tools/WeblibAudit.lean) checks that each audited local module and the audit helper resolve to the expected `.olean` under `.lake/build/lib/lean`. It checks the origin of direct Spec and Impl imports, permissions by layer and unused grants. This checks search path resolution, not the integrity of an existing build directory. Use clean builds in CI. It follows axiom dependencies of audited declarations through external theorems. The allowed set is `propext`, `Classical.choice` and `Quot.sound`. Reject proofs that rely on `sorry` or extra axioms.
- `spec` audits Spec and Weblib. `proofs` adds Impl and Greeting. Other examples receive compilation checks, with the optional Mathlib bridge [checked separately](../docs/standards/reuse.md). The axiom audit does not cover every unused external declaration, external processes or build scripts.
- Reviewers check the meaning of each clause, assumptions of the theorem, provenance and the execution path. When adapting external code, record revision, original file, license, required notices and local changes. Report peers, input scope and gaps for differential PBT. Keep observations and proofs separate under the [coverage rules](../standards/README.md).
