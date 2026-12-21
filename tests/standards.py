"""Offline checks for the registry and upstream review logic."""

import hashlib
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import html_snapshot
import html_tree_cases
import standards as registry


class RegistryTests(unittest.TestCase):
    def setUp(self):
        self.sources, self.claims, self.suites = registry.load()

    def test_tracked_dependencies(self):
        self.assertIn("Utf8.validate_iff", self.claims["utf8.validate"]["theorems"])
        self.assertTrue({"html.attr.unique", "html.token.duplicate"} <=
                        registry.impact(self.claims, {"infra"}).keys())
        self.assertEqual(registry.impact(self.claims, {"html#parse-error-duplicate-attribute"}),
                         {"html.token.duplicate": ["html#parse-error-duplicate-attribute"],
                          "html.attr.agreement": ["html.token.duplicate"],
                          "html.token.run": ["html.token.duplicate"],
                          "html.syntax.tags": ["html.attr.agreement"],
                          "html.syntax.layout": ["html.syntax.tags"],
                          "html.serialize.escape": ["html.token.run"],
                          "html.tree.initial": ["html.token.run"],
                          "html.tree.modes": ["html.tree.initial"],
                          "html.parser.feedback": ["html.tree.modes", "html.token.run"],
                          "html.parser.session": ["html.parser.feedback"]})

    def test_tree_cases_preserve_input(self):
        data = ("#description\nEdge cases\n#data\na\r\n\x00\n\n#errors\n#script-off\n#document-fragment\nsvg title\n"
                "#document\n| \"a\n�\n\"\n\n#data\n\n#errors\n#script-on\n#document\n")
        self.assertEqual(list(html_tree_cases.cases(data)), [
            ("a\r\n\x00\n", "svg title", False, True, '| "a\n�\n"'),
            ("", None, True, False, "")])
        for bad in ("#data\n\n#errors\n", "#data\nx\n#errors\n#script-on\n#script-off\n#document\n"):
            with self.assertRaises(ValueError):
                list(html_tree_cases.cases(bad))

    def test_tree_pins(self):
        pin = self.suites["wpt-html"]
        for bad in ({"base": "https://example.org/"}, {"files": {}},
                    {"files": {"../x.dat": "a" * 64}}, {"files": {"x.dat": "bad hash"}}):
            with self.assertRaises(ValueError):
                registry.check_fixture({**pin, **bad}, "wpt-html")
        with patch.dict(html_tree_cases.os.environ, {"WEBLIB_HTML_TREES": ""}):
            with self.assertRaisesRegex(ValueError, "hash mismatch"):
                list(html_tree_cases.records(pin, lambda _: b"changed"))
            empty = {**pin, "files": {"empty.dat": hashlib.sha256(b"").hexdigest()}}
            with self.assertRaisesRegex(ValueError, "incomplete tree fixture"):
                list(html_tree_cases.records(empty, lambda _: b""))

    def test_html_table_rejects_bad_rows(self):
        row = '<tr id=entity-amp><td> <code>amp;</code> <td> U+00026 <td>'
        self.assertIn('("amp;", [Char.ofNat 0x00026])', html_snapshot.render(row))
        for broken in (row * 2, row.replace("amp;", "amp;z"), row.replace("<code>", "")):
            with self.subTest(broken=broken), self.assertRaises(ValueError):
                html_snapshot.render(broken)

    def test_html_index_resolves_quoted_ids(self):
        source = ('<h2 id="a&amp;b"><span class=secno>1</span>'
                  '<dfn id="attribute-name-state">example</dfn><h2 id=index >')
        section, = html_snapshot.inventory(source)
        self.assertEqual(section[:2], ("1", "a&b"))
        self.assertIn("html.token.name", section[2])

    def test_html_fixtures_have_claims(self):
        registered = {suite for suite in self.suites if "html" in suite}
        self.assertEqual(registered, {p.parent.name for p in
                                     (registry.ROOT / "tests").glob("*html*/upstream.json")})

    def load_rows(self, rows):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp) / "docs/standards"
            for group in ("sources", "claims"):
                (directory / group).mkdir(parents=True)
            (directory / "sources/rfc3629.json").write_text(json.dumps(self.sources["rfc3629"]))
            (directory / "claims/test.json").write_text(json.dumps(rows))
            return registry.load(Path(tmp))[1]

    def test_transitive_impact_in_any_file_order(self):
        row = self.claims["utf8.validate"]
        rows = [{**row, "id": "outer", "requires": ["inner"]},
                {**row, "id": "inner", "requires": [row["id"]]}, row]
        claims = self.load_rows(rows)
        self.assertEqual(registry.impact(claims, {"utf8.validate"}),
                         {"utf8.validate": ["utf8.validate"], "inner": ["utf8.validate"],
                          "outer": ["inner"]})

    def test_bad_claims(self):
        row = self.claims["utf8.validate"]
        for reason, rows in [
            ("duplicate claim", [row, row]),
            ("unknown dependencies", [{**row, "requires": ["missing"]}]),
            ("cycle", [{**row, "requires": [row["id"]]}]),
            ("unknown source", [{**row, "clauses": ["absent#x"]}]),
            ("invalid claim fields", [{**row, "proved": True}]),
        ]:
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                self.load_rows(rows)

    def test_declaration_kind_in_compiled_environment(self):
        # Give the audit a private working directory, leaving tracked files intact.
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "docs/standards/claims"
            path.mkdir(parents=True)
            bad = {**self.claims["utf8.validate"], "theorems": ["Utf8.Valid"]}
            (path / "bad.json").write_text(json.dumps([bad]))
            result = subprocess.run(["lean", registry.ROOT / "tests/Proofs.lean"], cwd=tmp,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("Utf8.Valid is not a theorem", result.stdout)

    def test_live_page_selects_a_snapshot(self):
        pin = self.sources["html"]
        page = f'<a id="commit-snapshot-link" href="/commit-snapshots/{"a"*40}/">'
        with patch.object(registry, "fetch", return_value=page.encode()):
            self.assertEqual(registry.latest_snapshot(pin["current"]),
                             pin["current"] + "commit-snapshots/" + "a"*40 + "/")

    def test_diff_marks_changed_and_removed_sections(self):
        before = '<h2 id=attributes-2>A<h2 id=attribute-name-state>B<h2 id=parse-error-duplicate-attribute>C'
        with patch.object(registry, "pinned", return_value=before), tempfile.TemporaryDirectory() as d:
            candidate = Path(d) / "candidate.html"
            candidate.write_text('<h2 id=attributes-2>X<h2 id=attribute-name-state>B')
            # Only claims whose anchors are in this miniature snapshot.
            claims = {k: v for k, v in self.claims.items() if k in {
                "html.attr.name", "html.attr.unique", "html.token.name",
                "html.token.duplicate", "html.attr.agreement"}}
            result = registry.compare("html", self.sources["html"], claims, candidate)
        self.assertEqual(result["sections"], {"html#attributes-2": "changed",
                                             "html#parse-error-duplicate-attribute": "missing"})
        self.assertEqual(set(result["review"]), {"html.attr.name", "html.attr.unique",
                                                 "html.token.duplicate", "html.attr.agreement"})

    def test_hash_mismatch(self):
        with patch.object(registry, "fetch", return_value=b"changed"):
            with self.assertRaisesRegex(ValueError, "hash mismatch"):
                registry.pinned(self.sources["html"])

    def test_nested_anchors_and_missing_targets(self):
        data = '<h3 id=a>A</h3>\n<dfn id=b>B</dfn>\n<h3 id=c>C</h3>'
        blocks = registry.Sections(data, {"b", "c", "gone"}).blocks
        self.assertEqual(blocks, {"b": data[:data.index("<h3 id=c")], "c": "<h3 id=c>C</h3>"})
        with patch.object(registry, "pinned", return_value=data):
            with self.assertRaisesRegex(ValueError, "missing anchors"):
                registry.baseline("html", self.sources["html"], self.claims)


if __name__ == "__main__":
    unittest.main()
