# Measuring standards coverage

[Policies](README.md) · [Milestones](../README.md#milestones) · [日本語](coverage.ja.md) · [Selection policy](scope.md) · [Targets](../docs/progress/targets.md) · [Comparisons](../docs/progress/comparisons.md)

Weblib tracks a document at a specific edition. A percentage describes the **reviewed inventory of rules** for that document. It measures neither lines of prose nor the likelihood that an implementation is correct. Review the inventory alongside the source. A missing rule, a misleading translation or a weak contract can pass the mechanical checks.

## Read a result

The README shows how many Internet Standards and WHATWG documents have reached **In Progress** or a later stage. The chart below those counts shows up to 12 documents, ordered by Spec coverage. Expand the tables for exact fractions, links to every inventory and the breakdown by collection. The same command generates the English and Japanese charts for desktop and mobile.

A document with a partial inventory contributes only its identified requirements and operations to the totals. For example, [HTML](../docs/progress/whatwg-html.md#scopes) is in progress. Its SSE row covers two sections. Each row uses the same evidence and peer classification rules. Scopes can overlap, so do not sum the rows.

For [JSON Pointer](../docs/progress/rfc6901.md), the generated tests compare decoded keys against JavaScript and nlohmann/json. A pointer to a missing member can decode perfectly. Those tests give no credit for selecting a value from a document.

| Column | Numerator | Denominator |
| --- | --- | --- |
| Spec | Requirements with audited Spec declarations and no outstanding gap | All requirements, including partial and uncovered ones |
| Impl | Operations with a function, a specification and an audited conformance theorem | All identified implementation tasks, including open ones |
| Interop | Requirements whose listed observations all occurred in a successful differential property test | Requirements with observable behavior, including ones without a test |

Each document report partitions credited Interop requirements by comparison source. An **implementation** is an existing library or runtime. An **independent model** is a separate interpretation written for comparison, such as the [sequential store](../Interop/JsonRpc/store.mjs). A requirement using **both** counts once, even when different conditions use different sources. Follow a hit count to see the peer for that condition.

One requirement has one vote within its inventory. One operation may cover several requirements and vice versa. Reused operations count in each relevant document. Do not add groups together. The inventories use different granularities and are not a score for the entire Web.

- **Not Started** has no recorded evidence. Creating an inventory alone gives no credit.
- **In Progress** has evidence, including partial work, but some specification work remains.
- **Formalized** has a nonempty, fully covered Spec inventory with no pending sections.
- **Interop Tested** is Formalized with all listed operations proved and all comparable requirements exercised. Both denominators must be positive. This is evidence for the named peers and inputs only.

An unclassified section makes all three fractions unknown (`?`). An empty denominator displays as `—`. A fixed corpus, an example, a test that only checks one implementation, and a branch that the generator never reached do not earn Interop credit. Failed or skipped suites prevent publication of a new report. Read the separate [case counts](../docs/progress/comparisons.md) for matched, discretionary and unsupported inputs.

## Add or revise a document

Choose one edition and a set of sections or stable requirement IDs. Check the pinned original and open requirements. Run `python3 tools/progress find <id>` with a document ID or a fully qualified declaration name to find existing evidence. Keep ordinary clause changes out of the catalog.

1. Find its ID in [the catalog](../standards/catalog.json) or [the additional selections](../standards/selected.json). Preserve the ID across changes to the same target. Treat separately referenced editions as distinct documents. Keep obsolete editions cited by other standards in a named collection. For example, Validation uses RFC 4122, which RFC 9562 supersedes.
2. Pick an immutable source. Capture a commit snapshot for WHATWG. For a new document, extract an outline into a temporary file and inspect it first.

```sh
python3 tools/progress scaffold 'HTTP Semantics' 'RFC 9110' \
  https://www.rfc-editor.org/rfc/rfc9110.html numbered > /tmp/rfc9110.json
```

3. Compare the outline with the original table of contents. `numbered` reads HTML section and appendix IDs, `headings` reads explicit HTML heading IDs and `draft` reads numbered headings in plain text. Check unnumbered material, continuation paragraphs, algorithms, notes, tables and normative appendices. For another layout, extend [the extractor](../tools/progress/sources.py) and add a small fixture test **before** classifying the source. A successful extraction alone cannot establish completeness.
4. Create `standards/inventory/<id>.json`. Name the top-level Lean module families in `modules`, the other adopted documents used by the model in `uses`, and the scope of each external suite in `comparisons`. Shared families and cyclic references are allowed. The [bibliography](../docs/standards/references.md) tracks citations and edition changes independently. Weblib can choose a newer dependency, for example RFC 8259 for JSON-RPC.
5. Classify the whole source, including untouched requirements. Use stable IDs local to the document. Split distinct behaviors so a passing branch cannot hide an unmodeled one. Preserve actor, modality, inputs, exceptions and observable result. Include grammar, semantics and failure rules even without uppercase keywords. A SHOULD is a recommendation and a MAY grants permission. Keep both distinct from validity.
6. For each edition record the source terms in `rights.terms` and what Weblib uses in `rights.use`. Set `rights.notice` to the heading ID in [third-party notices](../THIRD_PARTY_NOTICES.md), such as `rfc-6901` for [RFC 6901](../standards/inventory/rfc6901.json). Use `null` only after checking that no notice is needed. CI checks entries and notice links. Reviewers check permissions. This gives no coverage credit.
7. Register evidence and regenerate. Review changes to the denominators separately from code changes. Record the reason for every dropped, split or excluded rule in the change description. Never delete an uncovered rule to improve the ratio. A successful build, an import or a count of passing examples alone earns no credit.

### Record format

Each section contains named requirement objects, or exactly one of `info` (explanatory material), `exclude` (out of scope with justification) and `pending` (classification outstanding). The value of each classification is a nonempty explanation. For mixed sections keep the requirements. See [RFC 6901](../standards/inventory/rfc6901.json) for a complete example.

For large documents, list unclassified heading IDs in `pendingSections` as in [HTML](../standards/inventory/whatwg-html.json). Together with `sections` they must cover the source outline exactly once. Preserve untouched sections and open requirements. Any pending section keeps the document fractions at `?`. Publish partial fractions only for named scopes with all their sections classified. Optional `scopes` map display names to lists of IDs in `sections`. Score each scope by the same rules, counting each operation that references at least one requirement in it. These views add no documents or requirements to the totals.

Use `uses` for dependencies with their own inventory. For a normative dependency on a target without an inventory, add a `sourceRefs` entry keyed by the target ID. Pin its `url`, `sha256`, `format` and the cited heading IDs in `sections`. All consumers must use the same edition. When an inventory is added, move the dependency to `uses` and review the edition. Both kinds of dependency appear in `dependents`. A source reference earns no credit for the referenced target.

For a source in `headings` format, record exact source fixtures in `excerpts` by mapping each cited section ID to its text fixture in a declared `Interop/<suite>/` directory. Check its terms before copying. `verify` matches the entire text of a `pre` block under that heading, allowing only line-ending normalization and surrounding newlines. Keep any adaptation separate. See the [HTML fixture](../Interop/Sse/stream.abnf) and [adapted grammar](../Spec/Sse/Grammar.lean).

```json
{
  "syntax": {
    "text": "Recognize the root and slash-separated tokens.",
    "spec": ["JsonPointer.Syntax", "JsonPointer.syntax_iff"],
    "pbt": ["JsonPointer.root", "JsonPointer.nested", "JsonPointer.rejected"]
  }
}
```

- `text` alone is uncovered. `spec` lists fully qualified declarations from Spec, including a definition. Add `gap` describing missing work to mark partial evidence. A definition can specify a relation directly. Prove claimed consequences separately.
- `pbt` names observed conditions as `Suite.condition`. The default is comparable and untested. Use `internal` with a reason only for a requirement without an external observation. Follow the [comparison policy](interop.md#attribute-each-observation) for grouping conditions by peer, recording hits and replaying failures.
- Each operation has `text` and a nonempty `requirements` list. A `candidate` identifies unproved code and gets no credit. Credit requires `function`, `contract` and `proof` together. The theorem type must mention both the function and the Spec contract. Include that contract in the Spec evidence for a listed requirement. Functions can be from Impl, executable definitions in Spec, or the three Lean UTF-8 primitives explicitly recognized by the checker. Check hypotheses and the precise direction of the theorem. For example, a left inverse alone does not establish both directions of a codec.
- Artifacts are indexed by [Lean’s audit](../tools/WeblibAudit.lean). It checks all project declarations in the audited modules for disallowed axiom dependencies. A recorded name, its source location and a type reference cannot establish that the reviewer selected the right theorem.

### Review a shared change

Run `python3 tools/progress dependents <id>` for a shared rule. The command follows `uses` and `sourceRefs` to direct and indirect consumers. Also inspect actual imports. Exercise a distinguishing case through each affected public API and both editions when they differ. Review the meaning of each changed requirement even if its ID and the counts stay the same.

### Check and update

Run from the repository root. Use Linux with Nix for the pinned comparisons. The inventory tools use only Python’s standard library.

```sh
python3 tools/progress lint
python3 tools/progress dependents rfc5234
python3 tools/progress find JsonPointer.Derived.parse
python3 tools/progress find rfc6901/unescape
python3 tools/progress find JsonRpc.silent
python3 tools/progress verify
python3 -m unittest discover -s tools/progress
nix develop -c python3 tools/progress write
nix flake check -L
```

Run `verify` for source changes, including pins, referenced headings and excerpts. It downloads each adopted source, checks its SHA-256 and compares the set of section IDs. JSON Schema uses the publisher’s commit-pinned HTML to avoid variation in delivery markup. The relative pointer draft uses archived text with links to the same numbered sections in the HTML edition. Review the full diff and affected dependencies before replacing a source pin. Do not accept a new hash just to clear a failure.

`write` runs the proof audit, examples and all comparisons before updating both READMEs and [the reports](../docs/progress/). Use `check` in place of `write` to detect drift without editing. Stage new files or use `git add -N` on them before running Nix checks in a Git checkout. CI recomputes the reports from the same Nix build as the proofs and suites, then compares fractions with the base revision. Online source verification runs separately.

Resolve inventory conflicts by stable ID, keeping each obligation once. Edit the READMEs outside the progress markers. Resolve conflicts in the generated sections and reports by regenerating once from the combined tree, then run `nix flake check -L`.

## Refresh milestones

Use the [selection policy](scope.md) to decide what to track. There are two ways to change the list.

### Curate a collection

1. Check the document ID and source URL in the [catalog](../standards/catalog.json) and [additional selections](../standards/selected.json). For a new document, add its title and a unique HTTPS URL to `standards/selected.json` under a stable ID. Use `rfc` and the number for an RFC.
2. List the IDs in [collections.json](../standards/collections.json) in reading order. The same ID may appear once in each of several collections. For a new collection, add its heading to [`GROUPS`](../tools/progress/inventory.py). Index memberships come from the catalog.
3. Run `python3 tools/progress lint` and [regenerate the reports](#check-and-update). Check the change in unique documents separately from changes in group sizes. An inventory can follow when work on that document begins.

For example, the [authentication collection](../docs/progress/targets.md#identity) reuses RFC 9110 from the catalog and adds RFC 9700 from the explicit selections. The latter is a Best Current Practice (BCP), outside the Standards Track filter. Thematic collections can include BCPs, informational documents and specifications from other publishers without changing that filter.

### Update the indexes

Run `python3 tools/progress refresh` only to propose a new [catalog](../standards/catalog.json). Review additions, removals, selection rules and hashes. If a selection enters the catalog, remove its entry from `standards/selected.json` and retain its ID in the collection. If a document still needed by a collection or inventory leaves the catalog, move it to the explicit selections and ensure it has a curated membership. A refresh does not update the edition pinned by an inventory.

- [RFC Index](https://www.rfc-editor.org/rfc-index.xml) — omit entries with `obsoleted-by`. The STD group uses current Internet Standard status and counts RFCs. WG groups use `wg_acronym` and current Internet, Draft or Proposed Standard status. JSON and JSONbis are separate groups.
- [WHATWG](https://spec.whatwg.org/) — one document per published entry.
- [CSS Snapshot 2024 §2.1](https://www.w3.org/TR/css-2024/#css-official) and [Unicode 17 §G](https://www.unicode.org/versions/Unicode17.0.0/#UAX_Changes) — the official CSS definition list and the version’s Unicode Standard Annexes.
