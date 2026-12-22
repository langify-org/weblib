"""Offline checks for inventory boundaries, evidence and counting rules."""
import tempfile
import unittest
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from unittest.mock import patch
from xml.etree import ElementTree

from dashboard import LIMIT, chart, featured
from inventory import Observation, STATES, check_notice, dependent_paths, hits_by_test, measure, target_lists, validate
from report import comparisons, detail, metrics, overview, target_list
from sources import anchors, digest, outline_hash, read, rfc_targets, verify


class Sources(unittest.TestCase):
    def test_index_uses_current_status_and_all_memberships(self):
        xml = b"""<rfc-index xmlns="example">
        <rfc-entry><doc-id>RFC1</doc-id><title>A</title><wg_acronym>httpbis</wg_acronym>
        <publication-status>PROPOSED STANDARD</publication-status>
        <current-status>INTERNET STANDARD</current-status></rfc-entry>
        <rfc-entry><doc-id>RFC2</doc-id><current-status>INTERNET STANDARD</current-status>
        <obsoleted-by><doc-id>RFC1</doc-id></obsoleted-by></rfc-entry>
        <rfc-entry><doc-id>RFC3</doc-id><wg_acronym>quic</wg_acronym>
        <current-status>EXPERIMENTAL</current-status></rfc-entry></rfc-index>"""
        targets = rfc_targets(xml)
        self.assertEqual(set(targets), {"rfc1"})
        self.assertEqual(targets["rfc1"]["groups"], ["std", "httpbis"])

    def test_extract_sections_not_paragraphs(self):
        html = b'<a id="section-2.3"></a><p id="section-2.3-1"></p><section id="appendix-A"></section>'
        self.assertEqual(anchors(html, "numbered"), ["section-2.3", "appendix-A"])
        self.assertEqual(anchors(b'<h2 id="test">Example</h2>', "headings"), ["test"])
        self.assertEqual(anchors(b'1. Introduction\n  2. ignored\n3.4. item', "draft"),
                         ["section-1", "section-3.4"])
        with self.assertRaises(ValueError):
            anchors(html + html, "numbered")

    def test_whatwg_snapshot_fragments(self):
        anchor = "hosts-(domains-and-ip-addresses)"
        url = "https://url.spec.whatwg.org/commit-snapshots/" + "a"*40 + "/"
        doc = dict(name="URL", edition="Snapshot", url=url, format="headings",
                   sha256="0"*64, sections={anchor: {"pending": "Classify"}}, outline=outline_hash([anchor]),
                   rights=dict(terms="Example terms", use="Reference only.", notice=None),
                   uses=[], modules=[], comparisons={}, operations={})
        validate("whatwg-url", doc, {})
        result = measure("whatwg-url", doc, {}, {})
        report = detail("whatwg-url", doc, {"whatwg-url": {"url": "https://url.spec.whatwg.org/"}},
                        result, {}, {})
        self.assertIn(url + "#hosts-%28domains-and-ip-addresses%29", report)
        with self.assertRaisesRegex(ValueError, "snapshot"):
            validate("whatwg-html", doc, {})

    def test_excerpts_must_match_a_whole_block_under_the_right_heading(self):
        html = (b'<h3 id="wire">Wire</h3><pre>\n<code>x = &lt;y&gt;</code>\r\nz = %x41\n</pre>'
                b'<h3 id="other">Other</h3><pre>x = &lt;y&gt;</pre>')
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "sample.abnf"
            path.write_text("x = <y>\nz = %x41\n")
            self.assertEqual(anchors(html, "headings", {"wire": path}), ["wire", "other"])
            with self.assertRaisesRegex(ValueError, "excerpt differs"):
                anchors(html, "headings", {"other": path})
            path.write_text("x = <y>\n")
            with self.assertRaisesRegex(ValueError, "excerpt differs"):
                anchors(html, "headings", {"wire": path})

    def test_verify_reference_subset_and_hash(self):
        parent = b'<h2 id="abc">A</h2>'
        source = b'<h2 id="one">One</h2><h2 id="two">Two</h2>'
        ref = dict(url="https://example.org/ref", sha256=digest(source), format="headings", sections=["two"])
        doc = dict(url="https://example.org/", sha256=digest(parent), format="headings",
                   sections={"abc": {}}, sourceRefs={"ref": ref})
        with patch("sources.fetch", side_effect={doc["url"]: parent, ref["url"]: source}.__getitem__), \
                redirect_stdout(StringIO()):
            verify("parent", doc)
            ref["sections"] = ["missing"]
            with self.assertRaisesRegex(ValueError, "missing referenced sections"):
                verify("parent", doc)
            ref.update(sections=["one"], sha256="0"*64)
            with self.assertRaisesRegex(ValueError, "reference content changed"):
                verify("parent", doc)

    def test_duplicate_keys_never_overwrite(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "inventory.json"
            path.write_text('{"section":{"items":1,"items":2}}')
            with self.assertRaisesRegex(ValueError, "duplicate JSON key"):
                read(path)


class Targets(unittest.TestCase):
    def setUp(self):
        self.index = {"rfc9110": {"title": "HTTP Semantics", "groups": ["std", "httpbis"],
                                  "url": "https://www.rfc-editor.org/rfc/rfc9110.html"}}
        self.selected = {"rfc9700": {"title": "OAuth security",
                                      "url": "https://www.rfc-editor.org/rfc/rfc9700.html"}}
        self.collections = {"identity": ["rfc9700", "rfc9110"]}

    def targets(self):
        return target_lists(self.index, self.selected, self.collections)

    def test_collection_can_reuse_a_catalog_entry_without_granting_credit(self):
        targets, groups = self.targets()
        self.assertEqual(groups["identity"], ["rfc9700", "rfc9110"])
        self.assertEqual(groups["std"], ["rfc9110"])
        self.assertEqual(groups["httpbis"], ["rfc9110"])
        self.assertIn("0 of 2 documents have an inventory", overview({}, groups, {}, False))
        self.assertIn("全 2 文書のうち 0 文書に棚卸し記録あり", overview({}, groups, {}, True))
        listing = target_list({"retrieved": "2026-01-01"}, targets, groups, {})
        self.assertEqual(listing.count("Not Started"), 4)
        self.assertIn("RFC 9700 · OAuth security", listing)

    def test_no_duplicate_source_for_an_existing_id(self):
        self.selected.update(self.index)
        with self.assertRaisesRegex(ValueError, "duplicate milestone target"):
            self.targets()

    def test_no_duplicate_source_under_an_alias(self):
        self.selected["other"] = self.selected["rfc9700"]
        self.collections["identity"].append("other")
        with self.assertRaisesRegex(ValueError, "duplicate.*URL"):
            self.targets()

    def test_no_stale_empty_or_repeated_memberships(self):
        for keys in (["rfc9700", "missing"], [], ["rfc9700", "rfc9700"]):
            with self.subTest(keys=keys), self.assertRaisesRegex(ValueError, "identity"):
                self.collections["identity"] = keys
                self.targets()

    def test_no_unlisted_selection(self):
        self.collections["identity"] = ["rfc9110"]
        with self.assertRaisesRegex(ValueError, "rfc9700"):
            self.targets()

    def test_memberships_have_one_source(self):
        self.selected["rfc9700"]["groups"] = ["identity"]
        with self.assertRaisesRegex(ValueError, "collections.json"):
            self.targets()
        del self.selected["rfc9700"]["groups"]
        self.index["rfc9110"]["groups"].append("identity")
        with self.assertRaisesRegex(ValueError, "index groups"):
            self.targets()

    def test_curated_lists_cannot_replace_or_invent_index_groups(self):
        for name in ("std", "unknown"):
            with self.subTest(group=name), self.assertRaisesRegex(ValueError, name):
                self.collections = {name: ["rfc9700"]}
                self.targets()


class Dashboard(unittest.TestCase):
    def setUp(self):
        self.groups = {"std": ["a", "b", "c", "d"], "whatwg": ["b", "e"]}
        self.docs = {"a": {"name": "A & <B>"}, "b": {"name": "B"}, "c": {"name": "C"}}
        self.results = {
            "a": dict(status=STATES[1], spec=[1, 4], impl=[0, 0], interop=[0, 4], pending=0),
            "b": dict(status=STATES[2], spec=[1, 1], impl=[0, 1], interop=[0, 1], pending=0),
            "c": dict(status=STATES[0], spec=[0, 0], impl=[0, 0], interop=[0, 0], pending=1),
        }

    def test_charts_use_measured_fractions_and_label_unknowns(self):
        for ja in (False, True):
            for compact in (False, True):
                svg = chart(self.docs, self.groups, self.results, ja, compact)
                root = ElementTree.fromstring(svg)
                self.assertEqual(root.get("width"), "400" if compact else "800")
                labels = [t.text for t in root.findall("{*}text")]
                self.assertIn("2 / 4 着手済み" if ja else "2 / 4 started", labels)
                self.assertLess(labels.index("B"), labels.index("A & <B>"))
                self.assertEqual(labels.count("?"), 3)
                self.assertEqual(labels.count("—"), 1)
                self.assertIn("25.0%", labels)
                self.assertIn("0%", labels)
                bars = root.findall("{*}rect[@class='spec']")
                self.assertEqual(float(bars[0].get("width")), 4 * float(bars[1].get("width")))
                self.assertIn("prefers-color-scheme:dark", svg)

    def test_readme_counts_overlapping_targets_once(self):
        for ja in (False, True):
            md = overview(self.docs, self.groups, self.results, ja)
            self.assertIn("全 5 文書のうち 3 文書" if ja else "3 of 5 documents", md)
            base = "docs/progress/dashboard" + (".ja" if ja else "")
            self.assertIn(f'srcset="{base}.compact.svg"', md)
            self.assertIn(f'src="{base}.svg"', md)

    def test_only_chart_is_limited(self):
        for i in range(LIMIT):
            key = f"extra{i}"
            self.docs[key] = {"name": key}
            self.groups["std"].append(key)
            self.results[key] = self.results["a"]
        selected = featured(self.docs, self.results)
        self.assertEqual(len(selected), LIMIT)
        self.assertEqual(selected[0], "b")
        self.assertNotIn("c", selected)
        md = overview(self.docs, self.groups, self.results, False)
        self.assertIn(f"first {LIMIT} documents", md)
        self.assertIn("[C](docs/progress/c.md)", md)


class Evidence(unittest.TestCase):
    def test_dependency_paths_handle_cycles_and_multiple_consumers(self):
        docs = {k: dict(uses=v) for k, v in dict(uri=[], pointer=["uri"], core=["pointer", "validation"],
                                                 validation=["uri", "core"], other=[]).items()}
        self.assertEqual(list(dependent_paths(docs, "uri")),
                         [("uri", "pointer"), ("uri", "validation"), ("uri", "pointer", "core")])
        self.assertEqual(list(dependent_paths(docs, "core")), [("core", "validation")])
        self.assertEqual(list(dependent_paths(docs, "other")), [])
        with self.assertRaisesRegex(ValueError, "no inventory"):
            list(dependent_paths(docs, "missing"))

    def setUp(self):
        self.rule = {"text": "A condition"}
        self.op = {"text": "A decision", "requirements": ["rule"]}
        sections = {"a": {"rule": self.rule}, "b": {"info": "Background"}}
        self.doc = dict(name="Example", edition="1", url="https://example.org/", format="headings",
                        sha256="0"*64, outline=outline_hash(sections), sections=sections, modules=[], uses=[],
                        rights=dict(terms="Example terms", use="Modeled syntax.", notice=None),
                        comparisons={}, operations={"decide": self.op})
        self.symbols = {
            "Requirement": dict(file="Spec/Test.lean", theorem=False),
            "decide": dict(file="Impl/Test.lean", theorem=False),
            "correct": dict(file="Impl/Test.lean", theorem=True, typeRefs=["decide", "Requirement"]),
        }
        self.hits = {"JsonPointer.root": Observation(2, frozenset({"implementation"})),
                     "JsonPointer.nested": Observation(0, frozenset({"model"}))}

    def result(self):
        validate("x", self.doc, {"x": self.doc})
        return measure("x", self.doc, self.symbols, self.hits)

    def prove(self):
        self.rule.update(spec=["Requirement"])
        self.op.update(function="decide", contract="Requirement", proof="correct")

    def compare(self):
        self.doc["comparisons"] = {"JsonPointer": "Example comparison"}
        self.rule.update(pbt=list(self.hits))

    def test_record_terms_and_use_for_every_edition(self):
        for field in ("terms", "use"):
            with self.subTest(field=field):
                old = self.doc["rights"][field]
                self.doc["rights"][field] = " "
                with self.assertRaisesRegex(ValueError, "source terms"):
                    self.result()
                self.doc["rights"][field] = old

    def test_notice_link_and_coverage(self):
        heading = "## RFC 1234\n"
        check_notice("x", None, heading)
        check_notice("x", "rfc-1234", heading)
        for text in ("## Wrong", heading * 2):
            with self.assertRaisesRegex(ValueError, "third-party notice"):
                check_notice("x", "rfc-1234", text)
        before = self.result()
        self.doc["rights"]["notice"] = "rfc-1234"
        self.assertEqual(before, self.result())
        report = detail("x", self.doc, {"x": {"url": self.doc["url"]}}, before, {}, {})
        self.assertIn("Example terms. Modeled syntax.", report)
        self.assertIn("THIRD_PARTY_NOTICES.md#rfc-1234", report)

    def test_stages_and_zero_hits(self):
        self.assertEqual(self.result()["status"], STATES[0])
        self.rule.update(spec=["Requirement"], gap="Only some inputs")
        self.assertEqual(self.result()["status"], STATES[1])
        self.assertEqual(self.result()["spec"], [0, 1])
        del self.rule["gap"]
        self.assertEqual(self.result()["status"], STATES[2])
        self.prove()
        self.compare()
        self.assertEqual(self.result()["status"], STATES[2])
        self.assertEqual(self.result()["interop"], [0, 1])
        self.hits["JsonPointer.nested"] = self.hits["JsonPointer.nested"]._replace(count=1)
        self.assertEqual(self.result()["status"], STATES[3])
        self.doc["sections"]["b"] = {"pending": "Awaiting review"}
        self.assertEqual(self.result()["status"], STATES[1])
        self.assertEqual(metrics(self.result()), ["?"] * 3)

    def test_section_scope_preserves_document_boundary(self):
        self.prove()
        self.compare()
        self.hits["JsonPointer.nested"] = self.hits["JsonPointer.nested"]._replace(count=1)
        self.doc["sections"]["b"] = {"other": {"text": "Unreviewed operation"}}
        self.op["requirements"].append("other")
        self.doc["operations"]["outside"] = {"text": "Open operation", "requirements": ["other"]}
        self.doc.update(scopes={"One": ["a"]}, pendingSections=["c"], outline=outline_hash(["a", "b", "c"]))
        result = self.result()
        self.assertEqual(result["pending"], 1)
        self.assertEqual(result["status"], STATES[1])
        self.assertEqual(metrics(result), ["?"] * 3)
        self.assertEqual(result["impl"], [1, 2])
        self.assertEqual(result["scopes"]["One"]["status"], STATES[3])
        self.assertEqual(metrics(result["scopes"]["One"]), ["1/1 (100.0%)"] * 3)
        self.doc["pendingSections"].append("a")
        with self.assertRaisesRegex(ValueError, "pending sections"):
            self.result()
        self.doc["pendingSections"] = []
        with self.assertRaisesRegex(ValueError, "section list changed"):
            self.result()

    def test_reference_is_traceable_without_credit_or_phantom_inventories(self):
        url = "https://encoding.spec.whatwg.org/commit-snapshots/" + "a"*40 + "/"
        ref = dict(url=url, format="headings", sha256="1"*64, sections=["utf-8-decoder"])
        key = "whatwg-encoding"
        self.doc["sourceRefs"] = {key: ref}
        docs, targets = {"x": self.doc}, {"x": {"url": self.doc["url"]}, key: {}}
        validate("x", self.doc, docs, targets)
        self.assertEqual(list(dependent_paths(docs, key)), [(key, "x")])
        result = measure("x", self.doc, self.symbols, self.hits)
        self.assertEqual(result["status"], STATES[0])
        self.assertIn(url + "#utf-8-decoder", detail("x", self.doc, targets, result, {}, {}))
        for inventories, known in [(docs, {}), ({**docs, key: {}}, targets)]:
            with self.assertRaisesRegex(ValueError, "target without an inventory"):
                validate("x", self.doc, inventories, known)
        ref["url"] = "https://encoding.spec.whatwg.org/"
        with self.assertRaisesRegex(ValueError, "snapshot"):
            validate("x", self.doc, docs, targets)

    def test_excerpt_requires_a_known_section_and_suite(self):
        self.doc.update(excerpts={"absent": "Interop/JsonPointer/keys.mjs"})
        with self.assertRaisesRegex(ValueError, "unknown excerpt section"):
            self.result()
        for file in ("Interop/JsonPointer/keys.mjs", "Interop/../README.md", "/tmp/x"):
            self.doc["excerpts"] = {"a": file}
            with self.assertRaisesRegex(ValueError, "declared Interop suite"):
                self.result()

    def test_scopes_overlap_without_inflating_credits(self):
        self.prove()
        self.compare()
        self.hits["JsonPointer.nested"] = self.hits["JsonPointer.nested"]._replace(count=1)
        self.doc["sections"]["b"] = {"second": dict(text="B", spec=["Requirement"], pbt=["JsonPointer.root"])}
        self.op["requirements"].append("second")
        self.doc.update(scopes={"Left": ["a"], "Right": ["b"], "Both": ["a", "b"]})
        result = self.result()
        self.assertEqual(result["byPeer"], dict(implementation=1, model=0, combined=1))
        self.assertEqual(result["impl"], [1, 1])
        for view in result["scopes"].values():
            self.assertEqual(view["impl"], [1, 1])
            self.assertEqual(sum(view["byPeer"].values()), view["interop"][0])
        self.assertEqual(result["scopes"]["Left"]["byPeer"]["combined"], 1)
        self.assertEqual(result["scopes"]["Right"]["byPeer"]["implementation"], 1)
        self.assertEqual(result["scopes"]["Both"]["byPeer"], result["byPeer"])
        md = overview({"x": self.doc}, {"std": ["x"]}, {"x": result}, False)
        self.assertIn("1 of 1 ", md)
        self.assertIn("2 requirements · 1 ", md)

    def test_pending_scope_stays_unknown_and_rejects_unknown_or_repeated_ids(self):
        self.prove()
        self.doc["sections"]["b"] = {"pending": "Needs review"}
        self.doc.update(scopes={"All": ["a", "b"]})
        result = self.result()
        self.assertEqual(metrics(result["scopes"]["All"]), ["?"] * 3)
        for ids in ([], ["a", "a"], ["a", "missing"]):
            self.doc.update(scopes={"Invalid": ids})
            with self.assertRaisesRegex(ValueError, "invalid section scope"):
                self.result()

    def test_empty_denominators_do_not_promote(self):
        self.rule.update(spec=["Requirement"], internal="No observable output")
        self.doc["operations"] = {}
        self.assertEqual(metrics(self.result())[1:], ["—", "—"])
        self.assertEqual(self.result()["status"], STATES[2])

    def test_candidate_not_credited(self):
        self.op["candidate"] = "decide"
        self.assertEqual(self.result()["impl"], [0, 1])

    def test_deleted_anchor(self):
        del self.doc["sections"]["b"]
        with self.assertRaisesRegex(ValueError, "section list"):
            self.result()

    def test_exclusion_requires_reason(self):
        self.doc["sections"]["b"] = {"exclude": " "}
        with self.assertRaisesRegex(ValueError, "reason"):
            self.result()

    def test_duplicate_requirement(self):
        self.doc["sections"]["b"] = {"rule": self.rule}
        with self.assertRaisesRegex(ValueError, "duplicate"):
            self.result()

    def test_missing_requirement(self):
        self.op["requirements"] = ["other"]
        with self.assertRaisesRegex(ValueError, "unknown requirement"):
            self.result()

    def test_missing_declaration(self):
        self.rule["spec"] = ["Missing"]
        with self.assertRaisesRegex(ValueError, "Missing"):
            self.result()

    def test_implementation_cannot_replace_spec(self):
        self.rule["spec"] = ["decide"]
        with self.assertRaisesRegex(ValueError, "Spec evidence"):
            self.result()

    def test_definition_cannot_replace_proof(self):
        self.prove()
        self.op["proof"] = "decide"
        with self.assertRaisesRegex(ValueError, "theorem"):
            self.result()

    def test_proof_cannot_transfer_to_unrelated_requirement(self):
        self.prove()
        self.doc["sections"]["b"] = {"other": {"text": "Unrelated condition"}}
        self.op["requirements"] = ["other"]
        with self.assertRaisesRegex(ValueError, "not linked"):
            self.result()

    def test_theorem_must_mention_both(self):
        self.prove()
        for name in ["decide", "Requirement"]:
            self.symbols["correct"]["typeRefs"] = [name]
            with self.assertRaisesRegex(ValueError, "both"):
                self.result()

    def test_missing_observation(self):
        self.compare()
        self.hits.clear()
        with self.assertRaisesRegex(ValueError, "observations missing"):
            self.result()

    def test_observations_are_bounded(self):
        peer = dict(model="reference", hits={"ok": 2})
        row = dict(suite="test", peers=[peer], node="v24", samples=1)
        with self.assertRaisesRegex(ValueError, "sample count"):
            hits_by_test([row])
        peer["hits"]["ok"] = 1
        with self.assertRaisesRegex(ValueError, "duplicate"):
            hits_by_test([row, row])

    def test_observation_requires_one_unambiguous_source_record(self):
        for bad in ({}, {"model": " "}, {"fixture": "published example"}):
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, "implementation"):
                hits_by_test([dict(suite="test", node="v24", samples=2, peers=[dict(bad, hits={"x": 1})])])
        repeated = [dict(model="model", hits={"x": 1}), dict(implementation="library", hits={"x": 1})]
        with self.assertRaisesRegex(ValueError, "duplicate observation"):
            hits_by_test([dict(suite="test", node="v24", samples=2, peers=repeated)])

    def test_peer_counts_partition_credited_requirements(self):
        self.compare()
        self.assertEqual(sum(self.result()["byPeer"].values()), 0)
        peers = [dict(implementation="library", hits={"root": 2}),
                 dict(model="decoder", hits={"nested": 1}),
                 dict(implementation="library", model="decoder", hits={"slash": 2})]
        runs = [dict(suite="JsonPointer", node="v24", samples=2, peers=peers)]
        self.hits = hits_by_test(runs)
        for key in self.hits:
            self.doc["sections"]["a"][key.split(".")[1]] = dict(text="Single condition", pbt=[key])
        result = self.result()
        self.assertEqual(result["interop"], [4, 4])
        self.assertEqual(result["byPeer"], dict(implementation=1, model=1, combined=2))
        report = detail("x", self.doc, {"x": {"url": self.doc["url"]}}, result, {}, self.hits)
        table = comparisons("", runs)
        for key in self.hits:
            self.assertIn(f"comparisons.md#obs-{key}", report)
            self.assertIn(f'id="obs-{key}"', table)
        self.assertIn("Independent model · decoder", table)
        self.assertIn("Implementation · library", table)
