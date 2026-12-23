# Measuring standards coverage

[Normative policies](README.md) · [日本語](coverage.ja.md) · [Milestones](../README.md#milestones) · [Selection policy](scope.md) · [Targets](../docs/progress/targets.md) · [Comparisons](../docs/progress/comparisons.md)

Weblib tracks each document at a specific pinned edition. A percentage describes the **reviewed inventory of rules** for that document. It measures neither lines of prose nor the likelihood that an implementation is correct. Review the inventory alongside the source: a missing rule, a misleading translation or a weak contract can pass every mechanical check.

## Read a result

The README shows how many Internet Standards and WHATWG documents have reached **In Progress** or a later stage. The chart below those counts shows up to 12 documents, ordered by Spec coverage. Expand the tables for exact fractions, links to every inventory and the breakdown by collection. The same command generates the English and Japanese charts for desktop and mobile.

A document with a partial inventory contributes only its identified requirements and operations to the totals. For example, [HTML](../docs/progress/whatwg-html.md#scopes) is in progress. Its SSE row covers two sections. Each row uses the same evidence and peer classification rules. Scopes can overlap, so do not sum the rows.

For [JSON Pointer](../docs/progress/rfc6901.md), the generated tests compare decoded keys against JavaScript and nlohmann/json. A pointer to a missing member can decode perfectly. Those tests give no credit for selecting a value from a document.

| Column | Numerator | Denominator |
| --- | --- | --- |
| Spec | Active protocol requirements with audited `Spec` declarations and no outstanding `gap` | All identified active protocol requirements, including partial and uncovered ones (excluding rule-level `exclude` items) |
| Impl | Operations with a `function`, a `contract` and an audited conformance `proof` | All identified implementation tasks, including open ones |
| Interop | Requirements whose listed observations all occurred in a successful differential property test and include at least one reviewed external `implementation` peer from [`policy/peers.json`](peers.json) | Active requirements with observable behavior, including ones without an external peer test |

Each document report partitions observed PBT requirements by comparison source. An **implementation** is an existing third-party library or runtime registered in [`policy/peers.json`](peers.json). An **independent model** is a separate in-repository interpretation written for comparison, such as the [sequential store](../Interop/JsonRpc/store.mjs); model-only checks are recorded in the report but **earn zero `Interop` coverage credit**. A requirement using **both** counts once in `Interop`, even when different conditions use different sources. Follow a hit count to see the peer for that condition.

One requirement has one vote within its inventory. One operation may cover several requirements and vice versa. Reused operations count in each relevant document. Do not add groups together: inventories use different granularities and are not a score for the entire Web.

- **Not Started** has no recorded evidence. Creating an inventory alone gives no credit.
- **In Progress** has evidence, including partial work, while some specification work remains.
- **Formalized** has a nonempty, fully covered `Spec` inventory with no pending sections.
- **Interop Tested** is Formalized with all listed operations proved and all comparable requirements verified against reviewed external implementations (`policy/peers.json`). Both denominators must be positive; independent models alone cannot reach **Interop Tested**. This is evidence for the named peers and inputs only.

An unclassified section makes all three whole-document fractions unknown (`?`). An empty denominator displays as `—`. A fixed corpus, an example, a test that only checks one implementation, and a branch that the generator never reached do not earn Interop credit. Failed or skipped suites prevent publication of a new report. Read the separate [comparisons report](../docs/progress/comparisons.md) for published and differential run results (with raw per-observation hit counts folded under `<details>`). Each document report (`docs/progress/<id>.md`) surfaces recorded peer bugs and separate-contract differences in a **Peer divergences and contract boundaries** table.

## Add or revise a document

1. Find its ID in [`standards/catalog.json`](../standards/catalog.json) or [`standards/selected.json`](../standards/selected.json). Preserve the ID across changes to the same target. Treat separately referenced editions as distinct documents. Keep obsolete editions cited by other standards in a named collection; for example, Validation uses RFC 4122, which RFC 9562 supersedes.
2. Pick an immutable source. Capture a 40-digit commit snapshot URL for WHATWG specifications. For a new document, extract an outline into a temporary file and inspect it first:

```sh
lake exe progress scaffold 'HTTP Semantics' 'RFC 9110' \
  https://www.rfc-editor.org/rfc/rfc9110.html numbered > /tmp/rfc9110.json
```

3. Compare the outline with the original table of contents. `numbered` reads HTML section and appendix IDs, `headings` reads explicit HTML heading IDs and `draft` reads numbered headings in plain text. Check unnumbered material, continuation paragraphs, algorithms, notes, tables and normative appendices. For another layout, extend [`tools/Progress/Sources.lean`](../tools/Progress/Sources.lean) and add a small fixture test **before** classifying the source. A successful extraction alone cannot establish completeness.
4. Create `standards/inventory/<id>.json`. Name the top-level Lean module families in `modules`, the other adopted documents used by the model in `uses`, the scope of each external suite in `comparisons`, and any peer bugs or contract boundaries backed by `Spec` theorems and minimal reproducer inputs in `divergences`. Shared families and cyclic references are allowed. The [bibliography](../docs/standards/references.md) tracks citations and edition changes independently; Weblib can choose a newer dependency, such as RFC 8259 for JSON-RPC.
5. **Account for every heading and protect denominators.** Classify the whole source outline, preserving untouched sections and open requirements. Use stable IDs local to the document. Split distinct behaviors so a passing branch cannot hide an unmodeled one. Preserve actor, modality, inputs, exceptions and observable result. Include grammar, semantics and failure rules even without uppercase keywords. Keep `SHOULD` recommendations and `MAY` permissions distinct from validity. Never infer completion from an import, a passing build or the number of passing examples, and **never delete or merge uncovered obligations to improve a ratio**.
6. For each edition, record the source terms in `rights.terms` and what Weblib uses in `rights.use`. Set `rights.notice` to the heading ID in [`THIRD_PARTY_NOTICES.md`](../THIRD_PARTY_NOTICES.md), such as `rfc-6901` for [`rfc6901.json`](../standards/inventory/rfc6901.json). Use `null` only after verifying that no notice is required. CI checks entries and notice links; human reviewers check legal permissions. Rights records earn no coverage credit.
7. Register evidence and regenerate reports. Review changes to denominators separately from code changes, recording the reason for every dropped, split or excluded rule in the PR description. When reconciling concurrent edits to the same inventory, merge by stable requirement ID so every obligation is retained once.

### Record format

Each section contains named requirement objects, or exactly one of `info` (explanatory material), `exclude` (out of scope with justification) and `pending` (classification outstanding). The value of each classification MUST be a nonempty explanation. For mixed sections that combine protocol rules with non-protocol host UI, operational or administrative prose, keep the section as a requirement map and mark only the non-protocol items with `"exclude": "<reason>"` alongside `"text"` (if every item in a section is out of scope, classify the whole section with `exclude` instead). Rule-level `exclude` items remain visible in the generated report and summary counts for auditability while staying out of protocol denominators and operations, and CI step summaries report `Excluded` count deltas alongside `Spec`, `Impl` and `Interop` denominators. See [`rfc6901.json`](../standards/inventory/rfc6901.json) for a complete example.

For large documents, list unclassified heading IDs in `pendingSections` as in [`whatwg-html.json`](../standards/inventory/whatwg-html.json). Together with `sections` they MUST cover the source outline without overlap. Any pending section keeps whole-document fractions at `?`. Optional `scopes` map display names to lists of IDs in `sections` whose headings are already classified. Score each scope by the same rules, counting each operation that references at least one requirement in it. Adding scopes adds no documents or requirements to global totals.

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

- `text` alone marks an uncovered requirement; `text` with `exclude` marks an audited out-of-scope prose item in a mixed section. `spec` lists public, fully qualified declarations from `Spec` (see [`private` visibility rules](lean-style.md#public-api-stability-and-private-declarations)), including at least one non-theorem definition. Every declaration cited in `spec`, `operations` or `divergences` MUST belong to the document's `modules` or the `modules` of its transitive `uses`. Add `gap` describing missing work to mark partial evidence (0 numerator credit). A definition can specify a relation directly; prove claimed consequences separately.
- `pbt` names observed conditions as `Suite.condition`. The default is comparable and untested. Only requirements with at least one reviewed external `implementation` peer ([`policy/peers.json`](peers.json)) earn `Interop` credit; model-only observations are reported without credit. Use `internal` with a reason only when a protocol requirement has no externally observable behavior. Record third-party peer bugs and separate-contract differences in `divergences` with all six required fields (`peer`, `section`, `kind`, `input`, `theorem`, `note`): `kind` MUST be `"bug"` (peer deviates from its own target standard) or `"contract"` (peer implements a different standard or recovery profile, such as MIME RFC 2045/2231 or WHATWG Fetch/MIMESniff), `input` is the concrete minimal reproducer input string, and `theorem` is an audited public `Spec` theorem proving the standard's reading on that reproducer. Each document report (`docs/progress/<id>.md`) renders `divergences` as a primary review table (**Peer divergences and contract boundaries**). Follow the [external comparison policy](interop.md) for peer API selection, unbiased generators, pure-agreement PBT, peer registration, seed pinning and counterexamples.
- Each operation in `operations` has `text` and a nonempty `requirements` list. A `candidate` identifies unproved code and earns no credit. Credit requires `function`, `contract` and `proof` together. The theorem type of `proof` MUST mention both `function` and the `Spec` `contract`, and that `contract` MUST appear in `spec` for at least one of the operation's `requirements`. Functions may live in `Impl`, computable definitions in `Spec`, or (for `rfc3629` and documents depending on it via `uses`) the three Lean UTF-8 primitives explicitly recognized by [`tools/Progress/Evidence.lean`](../tools/Progress/Evidence.lean). Reviewers MUST check theorem hypotheses and direction (for example, a left inverse alone does not prove a bidirectional round-trip).
- Artifacts are indexed by [`tools/WeblibAudit.lean`](../tools/WeblibAudit.lean), which audits all declarations in the target modules for disallowed axioms. Mechanical indexing confirms symbol existence and type references, not that the chosen theorem faithfully captures the prose clause.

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

`find` also accepts a document ID. `verify` downloads each adopted source and `sourceRefs` target, checks its SHA-256 and compares the set of section IDs and `excerpts`. JSON Schema uses the publisher's commit-pinned HTML to avoid variation in delivery markup. The relative pointer draft uses archived plain text with links to the same numbered sections in the HTML edition. Review the full diff and affected dependencies before replacing a source pin; **never accept a new hash merely to clear a verification failure**.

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
