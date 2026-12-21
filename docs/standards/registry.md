# Which guarantees need another look?

[Map](README.md) · [日本語](registry.ja.md) · [Review template](../../.github/PULL_REQUEST_TEMPLATE/standard.md)

Take `<div id=a ID=b></div>`. The author has written two attributes with matching names. A tokenizer continuing after the error keeps the first value. Inspecting the resulting tree alone loses the distinction between a duplicate and a single attribute. These are two separate [claims](claims/html.json), each with its own source clauses. [The agreement theorem](../html/README.md) connects the two rules under a spelling assumption.

The [UTF-8 claim](claims/utf8.json) has a different kind of evidence. [Utf8.validate_iff](../../Utf8.lean) relates a specific function to [Utf8.Valid](../../Utf8/Grammar.lean) for all byte arrays. It says nothing about HTML encoding detection. These records exercise the registry. They do not measure coverage of the standards.

## Inspect locally

Run these from the repository root. The first three commands need only Python 3.10+.

~~~sh
python3 tools/standards.py check
python3 tools/standards.py impact infra
python3 tools/standards.py impact 'html#attributes-2'
bash tests/check.sh proofs
python3 tools/standards.py report > /tmp/weblib-claims.json
~~~

- `check` validates metadata and dependencies offline. `impact` accepts a source, a registered clause, or a claim ID. Each result lists the clauses or prerequisite claims that caused it to be selected.
- The proof checks resolve names in the Lean environment and add registered theorems to the [transitive axiom audit](../../tests/Proofs.lean). Definitions cannot fill a theorem slot. A reviewer still checks that the statement captures the clause and that an implementation calls the function in the theorem.
- `report` runs those proof checks before emitting JSON with the Git commit, dirty flag, toolchain, pins, claims and audit results. Use a clean checkout for release evidence. It does not download sources or execute external cases. Keep output outside the tracked tree.

## Compare editions explicitly

~~~sh
python3 tools/standards.py verify
python3 tools/standards.py diff html
python3 tools/standards.py diff infra
# To compare another saved edition, supply its single-page HTML.
python3 tools/standards.py diff html --candidate /path/to/candidate.html
~~~

These commands use the network and never edit the pins. `verify` downloads the pinned files, checks their SHA-256 digests after HTTP decompression, and locates the referenced anchors and the tokenizer and tree-construction cases. It also checks the generated HTML entity, DOCTYPE and SVG tables. A mismatch warrants investigation before updating a hash.

`diff` checks the pinned baseline, then follows the current WHATWG page's commit snapshot link to compare like editions. A local candidate replaces only the second download. The output identifies the candidate and its hash, missing anchors, changed sections and claims to review. Each anchor selects the raw range from its nearest preceding heading (including itself) until the next heading of any level. A change to a neighboring error in the same table can trigger a review. Changes elsewhere can be missed. Check external definitions separately and read the upstream change before deciding.

## Maintain a claim

1. Add an edition under [sources](sources). The filename stem is the source ID. Keep the commit in the snapshot URL. For an RFC record the adopted errata separately. HTML and Infra have independent pins.
2. Copy a [claim](claims). Choose a stable ID independent of section numbering. Record the subject, statement, scope, distinguishing example and `source#anchor` clauses. Put only actual semantic prerequisites in `requires`, using other claim IDs. The [bibliography](references.md) serves a separate purpose.
3. List fully qualified Lean names visible from the audit. Leave absent evidence as empty arrays. Each test reference gives a suite ID and a case ID. For [tokenizer files](../../tests/html/upstream.json) use the unique description within the file. For [tree construction](../../tests/wpt-html/upstream.json) use the filename and one-based index, e.g. `tables01.dat#1`. Check the input at that index when upgrading. Run the [tokenizer](../../Interop/Html/compare.py) and [tree](../../Interop/Html/tree.py) comparisons separately.
4. Review upstream changes periodically and before adopting an edition. Record the affected claims, input examples, unresolved questions and migration advice in the PR. Keep the old pin until all published claims using it have been reviewed. Change the pin, claims, proofs and examples together. If the old interpretation was wrong, document affected releases and add a regression case separately from an upstream upgrade.
