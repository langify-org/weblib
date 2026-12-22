"""Unit tests for mandatory bilingual (.ja.md) pairs and Markdown link verification."""
import tempfile
import unittest
from pathlib import Path

from check import ROOT, check_repository, extract_anchors, extract_targets, gfm_slug


class DocsCheck(unittest.TestCase):
    def write(self, root: Path, rel: str, content: str) -> None:
        path = root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")

    def test_gfm_slug_handles_english_japanese_and_inline_code(self) -> None:
        self.assertEqual(gfm_slug("Public API stability and `private` declarations"),
                         "public-api-stability-and-private-declarations")
        self.assertEqual(gfm_slug("公開 API の安定性と `private` 宣言の扱い"),
                         "公開-api-の安定性と-private-宣言の扱い")
        self.assertEqual(gfm_slug("Add, update or remove a Lake dependency"),
                         "add-update-or-remove-a-lake-dependency")

    def test_valid_bilingual_pairs_and_single_language_exceptions(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.write(root, "README.md", "# Title\n\n[日本語](README.ja.md) · [Code](Spec/Example.lean#L1-L2)\n")
            self.write(root, "README.ja.md", "# タイトル\n\n[English](README.md) · [節](#詳細)\n\n## 詳細\n本文\n")
            self.write(root, "AGENTS.md", "# Agent Guide\n\nSee [README](README.md#title).\n")
            self.write(root, "THIRD_PARTY_NOTICES.md", "# Notices\n\n## RFC 6901\nText\n")
            self.write(root, "docs/progress/targets.md", "# Targets\n\n<a id=\"std\"></a>\n[Notice](../../THIRD_PARTY_NOTICES.md#rfc-6901)\n")
            self.write(root, "Spec/Example.lean", "def x := 1\ndef y := 2\n")
            count, errors = check_repository(root)
            self.assertEqual(count, 5)
            self.assertEqual(errors, [])

    def test_detects_missing_and_orphan_japanese_translations(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.write(root, "policy/trust.md", "# Trust\n")
            self.write(root, "policy/orphan.ja.md", "# 孤立\n")
            self.write(root, "AGENTS.ja.md", "# 不要\n")
            self.write(root, "AGENTS.md", "# Agents\n")
            _, errors = check_repository(root)
            joined = "\n".join(errors)
            self.assertIn("policy/trust.md: missing mandatory Japanese translation policy/trust.ja.md", joined)
            self.assertIn("policy/orphan.ja.md: orphan Japanese translation without canonical policy/orphan.md", joined)
            self.assertIn("AGENTS.ja.md: unexpected .ja.md for single-language file AGENTS.md", joined)

    def test_detects_broken_links_anchors_and_line_ranges_while_ignoring_code(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.write(root, "Spec/Sample.lean", "def a := 1\n")
            self.write(root, "README.md", "\n".join([
                "# Sample",
                "## Section",
                "## Section",
                "Valid duplicate [second](#section-1).",
                "Ignored inline `[bad](missing.md)` and comment <!-- [bad](also-missing.md) -->.",
                "```markdown",
                "[ignored in fence](nope.md)",
                "```",
                "Broken [file](missing.md), [anchor](#unknown), [escape](../outside.md), [line](Spec/Sample.lean#L5).",
            ]))
            self.write(root, "README.ja.md", "# サンプル\n")
            _, errors = check_repository(root)
            self.assertEqual(len(errors), 4, errors)
            joined = "\n".join(errors)
            self.assertIn("broken relative link 'missing.md'", joined)
            self.assertIn("missing heading/anchor '#unknown'", joined)
            self.assertIn("escapes repository root", joined)
            self.assertIn("out-of-range line anchor '#L5'", joined)

    def test_parentheses_in_link_destinations(self) -> None:
        self.assertEqual(extract_targets(
            '[link](docs/spec(v1).md "title") ![image](img(a(b)).png) '
            r'[escaped](spec\(v1\).md) [spaces](<two words.md>)'
        ), ["docs/spec(v1).md", "img(a(b)).png", "spec(v1).md", "two words.md"])
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.write(root, "AGENTS.md", "[missing](docs/spec(v1).md)")
            _, errors = check_repository(root)
            self.assertEqual(errors, ["AGENTS.md: broken relative link 'docs/spec(v1).md'"])

    def test_only_visible_headings_and_html_anchors_count(self) -> None:
        text = "\n".join([
            "<!--", "## Removed", "-->",
            "```html", '<a id="ghost"></a>', "```",
            '`<a name="inline"></a>`', '<a id="real"></a>',
            "## `parse_bytes`", "## _Example_ for parse_bytes",
        ])
        self.assertEqual(extract_anchors(text), {"real", "parse_bytes", "example-for-parse_bytes"})

    def test_code_in_headings_preserves_literal_punctuation_and_text(self) -> None:
        text = "## `_hidden_`\n## `<tag>`\n## [`parse_bytes`](spec(v1).md)"
        self.assertEqual(extract_anchors(text), {"_hidden_", "tag", "parse_bytes"})

    def test_linked_images_references_and_html_attributes(self) -> None:
        text = "\n".join([
            "[![logo](image(light).svg)](README.md)",
            "[readme]: <file name.md>",
            '<img src="a,b.png" srcset="img.png 1x, large.png 2x" data-id="ignored">',
        ])
        self.assertCountEqual(extract_targets(text), [
            "image(light).svg", "README.md", "file name.md", "a,b.png", "img.png", "large.png",
        ])
        self.assertEqual(extract_anchors(text), set())

    def test_relative_queries_keep_fragment_and_skip_query_for_lookup(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.write(root, "AGENTS.md", "# Title\n[ok](AGENTS.md?plain=1#title) [bad](?plain=1#absent)")
            _, errors = check_repository(root)
            self.assertEqual(errors, ["AGENTS.md: missing heading/anchor '#absent' in AGENTS.md"])

    def test_comment_markers_in_code_do_not_hide_real_links(self) -> None:
        text = "`<!--` [one](1.md)\n~~~html\n<!--\n~~~\n[two](2.md)\n<!-- hidden -->"
        self.assertEqual(extract_targets(text), ["1.md", "2.md"])

    def test_github_files_are_exempt_from_pairing_but_links_still_checked(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.write(root, ".github/SUPPORT.md", "[missing](missing.md)")
            _, errors = check_repository(root)
            self.assertEqual(errors, [".github/SUPPORT.md: broken relative link 'missing.md'"])

    def test_repository_markdown_passes(self) -> None:
        if (ROOT / "README.md").is_file():
            count, errors = check_repository(ROOT)
            self.assertGreater(count, 50)
            self.assertEqual(errors, [])


if __name__ == "__main__":
    unittest.main()
