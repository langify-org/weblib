import Docs

open Docs System

private def expect (text : String) (anchors links : List String) : IO Unit := do
  let page := parse text
  unless page.anchors.toList.mergeSort == anchors.mergeSort && page.links.toList.mergeSort == links.mergeSort do
    throw <| IO.userError s!"{text}\nanchors: {page.anchors.toList}\nlinks: {page.links}"

private def fixture (files : List (String × String)) (errors : List String := []) : IO Unit :=
  IO.FS.withTempDir fun root => do
    for (file, text) in files do
      let path := root / file
      IO.FS.createDirAll (path.parent.getD root)
      IO.FS.writeFile path text
    let (count, actual) ← check root
    unless count == (files.filter (·.1.endsWith ".md")).length &&
        actual.size == errors.length && errors.all (fun msg => actual.any (·.contains msg)) do
      throw <| IO.userError s!"checked {count} Markdown files, expected {errors}, got {actual}"

#eval do
  expect "# Public API stability and `private` declarations\n# 公開 API の安定性と `private` 宣言の扱い\n# Add, update or remove a Lake dependency"
    ["public-api-stability-and-private-declarations", "公開-api-の安定性と-private-宣言の扱い",
     "add-update-or-remove-a-lake-dependency"] []
  expect "[link](docs/spec(v1).md \"title\") ![image](img(a(b)).png) [escaped](spec\\(v1\\).md) [spaces](<two words.md>)"
    [] ["docs/spec(v1).md", "img(a(b)).png", "spec(v1).md", "two words.md"]
  expect ("<!--\n## Removed\n-->\n```html\n<a id=\"ghost\"></a>\n```\n`<a name=\"inline\"></a>`\n" ++
    "<a id=\"real\"></a>\n## `parse_bytes`\n## _Example_ for parse_bytes")
    ["real", "parse_bytes", "example-for-parse_bytes"] []
  expect "## `_hidden_`\n## `<tag>`\n## [`parse_bytes`](spec(v1).md)"
    ["_hidden_", "tag", "parse_bytes"] ["spec(v1).md"]
  expect ("[![logo](image(light).svg)](README.md)\n[readme]: <file name.md>\n" ++
    "<img src=\"a,b.png\" srcset=\"img.png 1x, large.png 2x\" data-id=\"ignored\">")
    [] ["image(light).svg", "README.md", "file name.md", "a,b.png", "img.png", "large.png"]
  expect "`<!--` [one](1.md)\n~~~html\n<!--\n~~~\n[two](2.md)\n<!-- hidden -->" [] ["1.md", "2.md"]
  expect "# A\n# A-1\n# A\n# A" ["a", "a-1", "a-2", "a-3"] []
  fixture [("README.md", "# Title\n\n[日本語](README.ja.md) · [Code](Spec/Example.lean#L1-L2)"),
    ("README.ja.md", "# タイトル\n\n[English](README.md) · [節](#詳細)\n\n## 詳細\n本文"),
    ("AGENTS.md", "# Agent Guide\n\nSee [README](README.md#title)."),
    ("THIRD_PARTY_NOTICES.md", "# Notices\n\n## RFC 6901\nText"),
    ("docs/progress/targets.md", "# Targets\n\n<a id=\"std\"></a>\n[Notice](../../THIRD_PARTY_NOTICES.md#rfc-6901)"),
    ("Spec/Example.lean", "def x := 1\ndef y := 2\n")]
  fixture [("policy/trust.md", "# Trust"), ("policy/orphan.ja.md", "# 孤立"),
    ("AGENTS.ja.md", "# 不要"), ("AGENTS.md", "# Agents")]
    ["policy/trust.md: missing mandatory Japanese translation policy/trust.ja.md",
     "policy/orphan.ja.md: orphan Japanese translation without canonical policy/orphan.md",
     "AGENTS.ja.md: unexpected .ja.md for single-language file AGENTS.md"]
  fixture [("Spec/Sample.lean", "def a := 1\n"), ("README.ja.md", "# サンプル"),
    ("README.md", "# Sample\n## Section\n## Section\nValid duplicate [second](#section-1).\n" ++
      "Ignored inline `[bad](missing.md)` and comment <!-- [bad](also-missing.md) -->.\n" ++
      "```markdown\n[ignored in fence](nope.md)\n```\nBroken [file](missing.md), [anchor](#unknown), " ++
      "[escape](../outside.md), [line](Spec/Sample.lean#L5).")]
    ["broken relative link 'missing.md'", "missing heading/anchor '#unknown'", "escapes repository root",
     "out-of-range line anchor '#L5'"]
  fixture [("AGENTS.md", "[missing](docs/spec(v1).md)")] ["AGENTS.md: broken relative link 'docs/spec(v1).md'"]
  fixture [("AGENTS.md", "# Title\n[ok](AGENTS.md?plain=1#title) [bad](?plain=1#absent)")]
    ["AGENTS.md: missing heading/anchor '#absent' in AGENTS.md"]
  fixture [(".github/SUPPORT.md", "[missing](missing.md)")] [".github/SUPPORT.md: broken relative link 'missing.md'"]
  fixture [("README.md", "# 例\n[ok](./#%E4%BE%8B) [bad](a.txt#L2)"), ("README.ja.md", "# 例"),
    ("a.txt", "one\n")] ["out-of-range line anchor '#L2'"]
  if ← (FilePath.mk "README.md").pathExists then
    let (count, errors) ← check "."
    unless count > 50 && errors.isEmpty do throw <| IO.userError s!"{count}: {errors}"
