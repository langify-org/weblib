# Measuring standards coverage

[Normative policies](README.md) · [日本語](coverage.ja.md) · [Coverage and milestones](../README.md#coverage-and-milestones) · [Selection policy](scope.md) · [Targets](../docs/progress/targets.md) · [Comparisons](../docs/progress/comparisons.md)

Weblib tracks each document at a specific pinned edition. Coverage ratios describe the **reviewed inventory of protocol rules** for that document—neither lines of prose nor a probability that an implementation is bug-free. Review every inventory alongside the pinned source against the [five residual audit holes](trust.md#residual-audit-holes-what-mechanical-checks-do-not-close): a missing clause, a coarse requirement or a lossy comparison adapter can pass every mechanical check.

## Read a result

The README displays two headline totals across active inventories—formalized requirements (`Spec`) and peer-tested observable requirements (`Interop`)—followed by an SVG chart of the top 12 standards and active section scopes, an open table of all tracked inventories and scopes with their peer and divergence counts, and a foldable breakdown of all 19 target collections (300 documents). The same command generates English and Japanese desktop and mobile charts deterministically.

A document with a partial inventory contributes only its identified requirements to the totals. For example, [HTML](../docs/progress/whatwg-html.md#scopes) and [HTTP Semantics](../docs/progress/rfc9110.md#scopes) have unclassified sections (`?` at whole-document level), while their classified scopes (`SSE`, `Fields · §5`, `Content-Type · §8.3`) have exact ratios and appear directly in the chart and table. Scopes can overlap, so do not sum scope rows.

For [JSON Pointer](../docs/progress/rfc6901.md), generated tests compare decoded key lists against an in-repository JS decoder and C++ `nlohmann/json`. Because a pointer to a missing member still decodes to a key list, those tests earn no `Interop` credit for selecting a value from a JSON document.

| Column | Numerator | Denominator |
| --- | --- | --- |
| **Spec** | Active protocol requirements with audited `Spec/` declarations and no outstanding `gap` | All identified active protocol requirements, including partial and uncovered ones (excluding rule-level `exclude` items) |
| **Interop** | Requirements whose listed `pbt` observations all occurred in a successful differential property test, include at least one reviewed external `implementation` peer from [`policy/peers.json`](peers.json), and belong to a document with kernel-checked `↔` `decisions` | Active requirements with externally observable behavior (`internal` omitted), including untested ones |
| **Peers & divergences** | Distinct reviewed external peers (`policy/peers.json`) exercised by the document or scope, paired with theorem-backed `divergences` split into peer bugs and separate-contract boundaries | Reported as concrete counts rather than a target ratio—complex specifications naturally exhibit `< 100%` `Interop` and non-zero ecosystem divergences |

Weblib intentionally reports **no standalone implementation-percentage (`Impl %`) metric**. Decision procedures in `Decide/` exist to bridge `Spec/` to `#eval` and `Interop/` through kernel-checked `↔` equivalences (`decisions`), never to encourage duplicate optimized data structures or unproved wishlist denominators.

Each document report partitions observed PBT requirements by comparison source. An **implementation** is a third-party library or runtime registered in [`policy/peers.json`](peers.json). An **independent model** is an in-repository reference script written for comparison, such as the [sequential store](../Interop/JsonRpc/store.mjs); model-only checks are recorded for transparency but **earn zero `Interop` coverage credit**. A requirement using **both** counts once in `Interop`.

One requirement has one vote within its inventory. Do not sum percentages across collections: inventories have different granularities and are not a score for the entire Web.

- **Not Started** has no recorded evidence. Creating an inventory alone gives no credit.
- **In Progress** has evidence, including partial work, while pending sections or uncovered requirements remain.
- **Formalized** has a nonempty, fully covered `Spec` inventory with zero pending sections.
- **Interop Tested** is **Formalized** with a positive observable `Interop` denominator completely verified against reviewed external implementations (`policy/peers.json`) through audited `↔` `decisions`. Independent models alone cannot reach **Interop Tested**. Guarantees remain bounded to the tested peers, adapter projections and sampled input space.

Any unclassified section keeps whole-document `Spec` and `Interop` ratios at `?`. An empty denominator displays as `—`. Fixed published corpora, usage examples, single-implementation tests and unreached generator branches earn zero `Interop` credit. Failed or skipped suites block report publication. Read the [comparisons report](../docs/progress/comparisons.md) for published-corpus and differential run summaries (with raw per-observation hit counts folded under `<details>`). Each document report (`docs/progress/<id>.md`) surfaces recorded peer bugs and separate-contract differences in **Peer divergences and contract boundaries** and lists audited `↔` bridges with their domain conditions in **Verified decision procedures**.

## Add or revise a document

1. Find its ID in [`standards/catalog.json`](../standards/catalog.json) or [`standards/selected.json`](../standards/selected.json). Preserve the ID across changes to the same target. Treat separately referenced editions as distinct documents. Keep obsolete editions cited by other standards in a named collection; for example, Validation uses RFC 4122, which RFC 9562 supersedes.
2. Pick an immutable source. Capture a 40-digit commit snapshot URL for WHATWG specifications. For a new document, extract an outline into a temporary file and inspect it first:

```sh
lake exe progress scaffold 'HTTP Semantics' 'RFC 9110' \
  https://www.rfc-editor.org/rfc/rfc9110.html numbered > /tmp/rfc9110.json
```

3. Compare the outline with the original table of contents. `numbered` reads HTML section and appendix IDs, `headings` reads explicit HTML heading IDs and `draft` reads numbered headings in plain text. Check unnumbered material, continuation paragraphs, algorithms, notes, tables and normative appendices. For another layout, extend [`tools/Progress/Sources.lean`](../tools/Progress/Sources.lean) and add a small fixture test **before** classifying the source. A successful extraction alone cannot establish completeness.
4. Create `standards/inventory/<id>.json`. Name the top-level Lean module families (`Spec/` and `Decide/`) in `modules`, other adopted documents used by the model in `uses`, kernel-checked `↔` decision bridges in `decisions`, external comparison scopes in `comparisons`, and peer bugs or contract boundaries backed by `Spec` theorems and minimal reproducer inputs in `divergences`. Shared families and cyclic references are allowed. The [bibliography](../docs/standards/references.md) tracks citations and edition changes independently; Weblib can choose a newer dependency, such as RFC 8259 for JSON-RPC.
5. **`[Soundness Invariant]` & `[Structural Heuristic]` Account for every heading and protect denominators.** Classify the whole source outline, preserving untouched sections and open requirements. Use stable IDs local to the document. Split distinct behaviors so a passing branch cannot hide an unmodeled one. Preserve actor, modality, inputs, exceptions and observable result. Include grammar, semantics and failure rules even without uppercase keywords. Keep `SHOULD` recommendations and `MAY` permissions distinct from validity. Never infer completion from an import, a passing build or passing examples, and **never delete or merge uncovered obligations to improve a ratio**.
6. For each edition, record the source terms in `rights.terms` and what Weblib uses in `rights.use`. Set `rights.notice` to the heading ID in [`THIRD_PARTY_NOTICES.md`](../THIRD_PARTY_NOTICES.md), such as `rfc-6901` for [`rfc6901.json`](../standards/inventory/rfc6901.json). Use `null` only after verifying that no notice is required. CI checks entries and notice links; human reviewers check legal permissions. Rights records earn no coverage credit.
7. Register evidence and regenerate reports. Review changes to denominators separately from code changes, recording the reason for every dropped, split or excluded rule in the PR description. When reconciling concurrent edits to the same inventory, merge by stable requirement ID so every obligation is retained once.

### Record format

Each section contains named requirement objects, or exactly one of `info` (explanatory material), `exclude` (out of scope with justification) and `pending` (classification outstanding). The value of each classification MUST be a nonempty explanation. For mixed sections that combine protocol rules with non-protocol host UI, operational or administrative prose, keep the section as a requirement map and mark only the non-protocol items with `"exclude": "<reason>"` alongside `"text"` (if every item in a section is out of scope, classify the whole section with `exclude` instead). Rule-level `exclude` items remain visible in generated reports and summary counts for auditability while staying out of protocol denominators, and CI step summaries report `Excluded` count deltas alongside `Spec`, `Interop` and `Peers / bugs / contracts`. See [`rfc6901.json`](../standards/inventory/rfc6901.json) for a complete example.

For large documents, list unclassified heading IDs in `pendingSections` as in [`whatwg-html.json`](../standards/inventory/whatwg-html.json). Together with `sections` they MUST cover the source outline without overlap. Any pending section keeps whole-document fractions at `?`. Optional `scopes` map display names to lists of IDs in `sections` whose headings are already classified. Score each scope by the same rules. Adding scopes adds no documents or requirements to global totals.

Use `uses` for dependencies that have their own inventory. If a model relies on a specific algorithm from a target without an inventory, add a `sourceRefs` entry keyed by the target ID, pinning its `url`, `sha256`, `format` and cited heading IDs in `sections`. All consumers MUST pin the exact same edition. When an inventory is later added for that target, move the dependency to `uses` and review the edition. Both `uses` and `sourceRefs` appear in `lake exe progress dependents <id>`. A `sourceRefs` entry earns no coverage credit.

For a source in `headings` format, `excerpts` can map a section ID to a text fixture in a declared `Interop/<suite>/` directory. Check its license terms before copying. `lake exe progress verify` matches the entire text of a `<pre>` block under that heading, allowing only line-ending normalization and surrounding newlines. Keep any adapted grammar separate; compare the [HTML fixture](../Interop/Sse/stream.abnf) with the [adapted Lean grammar](../Spec/Sse/Grammar.lean).

```json
{
  "syntax": {
    "text": "Recognize the root and slash-separated tokens.",
    "spec": ["JsonPointer.Syntax", "JsonPointer.syntax_iff"],
    "pbt": ["JsonPointer.root", "JsonPointer.nested", "JsonPointer.rejected"]
  }
}
```

- `text` alone marks an uncovered requirement; `text` with `exclude` marks an audited out-of-scope prose item in a mixed section. `spec` lists public, fully qualified declarations from `Spec/` (see [`private` visibility rules](lean-style.md#public-api-stability-and-private-declarations)), including at least one non-theorem definition. Every declaration cited in `spec`, `decisions` or `divergences` MUST belong to the document's `modules` or the `modules` of its transitive `uses`. Add `gap` describing missing work to mark partial evidence (0 numerator credit). A definition can specify a relation directly; prove claimed consequences separately.
- `pbt` names observed conditions as `Suite.condition`. The default is comparable and untested. Only requirements with at least one reviewed external `implementation` peer ([`policy/peers.json`](peers.json)) in a document declaring audited `↔` `decisions` earn `Interop` credit; model-only observations are reported without credit. Use `internal` with a reason only when a protocol requirement has no externally observable behavior. Record third-party peer bugs and separate-contract differences in `divergences` with all six required fields (`peer`, `section`, `kind`, `input`, `theorem`, `note`): `kind` MUST be `"bug"` (peer deviates from its own target standard) or `"contract"` (peer implements a different standard or recovery profile, such as MIME RFC 2045/2231 or WHATWG Fetch/MIMESniff), `input` is the concrete minimal reproducer input string, and `theorem` is an audited public `Spec` theorem proving the standard's reading on that reproducer. Follow the [external comparison policy](interop.md) for peer API selection, unbiased generators, pure-agreement PBT, peer registration, seed pinning and counterexamples.
- **`[Soundness Invariant]` `decisions` schema (`function`, `spec`, `iff`).** Optional `decisions` maps stable decision IDs to `{"function": "<fn>", "spec": "<contract>", "iff": "<theorem>"}` and is required whenever a document declares `Decide/` modules or earns external-peer `Interop` credit:
  - `spec` MUST be an audited `Spec/` declaration linked to at least one active requirement in the document or its transitive `uses`.
  - `function` MUST be an audited non-theorem computable declaration in `Decide/` or `Spec/` (or one of the three Lean UTF-8 primitives recognized by [`tools/Progress/Evidence.lean`](../tools/Progress/Evidence.lean) when `rfc3629` is in scope).
  - `iff` MUST be an audited theorem whose kernel `Expr` concludes `LHS ↔ RHS` without vacuous (`False`) or unreferenced `Prop` hypotheses, placing `function` on one side (without `spec`) and `spec` on the other side using only `Spec/` constants (zero `Decide/` constants). Any dependent certificate premise (such as `Abnf.Covered g name n`) is surfaced in the **Domain condition** column of `docs/progress/<id>.md`.
- Declarations and kernel `Iff` shapes are indexed by [`tools/WeblibAudit.lean`](../tools/WeblibAudit.lean) during axiom auditing. Mechanical checks confirm `↔` extension equality between `function` and `spec`, not that `spec` faithfully captures the English prose or that external JS adapters compare every output field.

### Check and update

Run from the repository root. `nix develop` provides Lean, `sha256sum`, curl for online sources and XMLStarlet for the RFC index. Use `nix develop .#interop` for all comparisons.

```sh
lake exe progress lint
lake exe progress dependents rfc5234
lake exe progress find JsonPointer.Derived.parse
lake exe progress find rfc6901/unescape
lake exe progress find JsonRpc.silent
lake exe progress verify
lake lean tools/Tests/Progress.lean
nix develop .#interop -c lake exe progress check
nix develop .#interop -c lake exe progress write
nix flake check -L
```

`find` accepts a declaration name, observation test, requirement ID or document ID. `verify` downloads each adopted source and `sourceRefs` target, checks its SHA-256 and compares the set of section IDs and `excerpts`. JSON Schema uses the publisher's commit-pinned HTML to avoid variation in delivery markup. The relative pointer draft uses archived plain text with links to the same numbered sections in the HTML edition. Review the full diff and affected dependencies before replacing a source pin; **never accept a new hash merely to clear a verification failure**.

`write` runs the proof audit, examples and all comparisons before updating `README.md`, `README.ja.md` and [`docs/progress/`](../docs/progress/). Keep hand-written README prose outside `<!-- progress:start -->` and `<!-- progress:end -->`, and resolve merge conflicts in generated sections by regenerating rather than hand-editing. Use `check` in place of `write` to detect drift without modifying files. Stage newly added files or run `git add -N` on them before invoking Nix checks in a Git checkout.

## Refresh milestones

Use the [selection policy](scope.md) to decide what to track. There are two ways to change the list.

### Curate a collection

1. Check the document ID and source URL in [`standards/catalog.json`](../standards/catalog.json) and [`standards/selected.json`](../standards/selected.json). For a new document, add its title and a unique HTTPS URL to `standards/selected.json` under a stable ID (use `rfc` plus the number for an RFC).
2. List the IDs in [`standards/collections.json`](../standards/collections.json) in reading order. The same ID may appear once in each of several collections. For a new collection, add its heading to [`groupTitles`](../tools/Progress/Catalog.lean). Index memberships come from the catalog.
3. Run `lake exe progress lint` and [regenerate the reports](#check-and-update). Check the change in unique documents separately from changes in collection sizes. An inventory can follow later when work on that document begins.

For example, the [authentication collection](../docs/progress/targets.md#identity) reuses RFC 9110 from the catalog and adds RFC 9700 from `selected.json`. Because RFC 9700 is a Best Current Practice (BCP), it falls outside the Standards Track filter; thematic collections can include BCPs, informational RFCs and specifications from other publishers without altering index filters.

### Update the indexes

Run `lake exe progress refresh` only to propose a deliberate update to [`standards/catalog.json`](../standards/catalog.json); keep ordinary clause work out of the global catalog. Review additions, removals, selection rules and hashes. If a selection enters the catalog, remove its entry from `standards/selected.json` and retain its ID in `standards/collections.json`. If a document still needed by a collection or inventory leaves the catalog, move it to `standards/selected.json` and ensure it has a curated membership. Refreshing the catalog never alters the edition pinned by an existing inventory.

- [RFC Index](https://www.rfc-editor.org/rfc-index.xml) — omit entries with `obsoleted-by`. The STD group uses current Internet Standard status and counts RFCs. WG groups use `wg_acronym` and current Internet, Draft or Proposed Standard status. JSON and JSONbis are separate groups.
- [WHATWG](https://spec.whatwg.org/) — one document per published entry.
- [CSS Snapshot 2024 §2.1](https://www.w3.org/TR/css-2024/#css-official) and [Unicode 17 §G](https://www.unicode.org/versions/Unicode17.0.0/#UAX_Changes) — the official CSS definition list and the version's Unicode Standard Annexes.
