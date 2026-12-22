import Progress.Publish
import Progress.Refresh

/-! Offline regression tests for edition selection, proof and observation
evidence, scopes, presentation, and failure paths in the progress CLI. -/
open Lean System Progress

private def expect (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw <| IO.userError s!"failed: {what}"

private def rejects (result : Check α) (message : String) : IO Unit := do
  match result with
  | .error e => expect (e.contains message) s!"expected {message}, got {e}"
  | .ok _ => throw <| IO.userError s!"expected failure: {message}"

private def fails (act : IO α) (message : String) : IO Unit := do
  let .error e ← act.toBaseIO | throw <| IO.userError s!"expected failure: {message}"
  expect (e.toString.contains message) s!"expected {message}, got {e}"

private def repeated (n : Nat) (c : Char) := String.ofList (List.replicate n c)

private def fixture : IO Document := do
  let pin : Pin := ⟨"https://example.org/", repeated 64 '0'⟩
  return {
    name := "Example", edition := "1", source := ⟨pin, .headings⟩
    rights := ⟨"Example terms", "Modeled syntax.", none⟩, outline := ← outlineHash ["a", "b"]
    modules := [], uses := [], comparisons := []
    sections := [("a", .rules [("rule", {text := "A condition"})]), ("b", .classified "info" "Background")]
    operations := [("decide", {text := "A decision", requirements := ["rule"]})]
  }

private def sources : IO Unit := do
  let xml := r#"<rfc-index xmlns="example">
    <rfc-entry><doc-id>RFC1</doc-id><title>A</title><wg_acronym>httpbis</wg_acronym>
    <publication-status>PROPOSED STANDARD</publication-status>
    <current-status>INTERNET STANDARD</current-status></rfc-entry>
    <rfc-entry><doc-id>RFC2</doc-id><current-status>INTERNET STANDARD</current-status>
    <obsoleted-by><doc-id>RFC1</doc-id></obsoleted-by></rfc-entry>
    <rfc-entry><doc-id>RFC3</doc-id><wg_acronym>quic</wg_acronym>
    <current-status>EXPERIMENTAL</current-status></rfc-entry></rfc-index>"#
  let targets ← rfcTargets xml
  expect (targets.map Prod.fst == ["rfc1"] && targets.head!.2.groups == ["std", "httpbis"]) "current status"
  let catalog ← buildCatalog [("rfc", xml), ("whatwg", "<dt><a href=\"https://url.spec.whatwg.org/\">URL</a>"),
    ("css", "id=\"css-official\"><dt><a href=\"https://www.w3.org/TR/CSS2/\">CSS &amp; more</a><h3"),
    ("unicode", "<td><a href=\"https://example.org/x#Modifications\">UAX\n #9</a><br>Title</td>")]
  expect (catalog.map Prod.fst == ["rfc1", "whatwg-url", "css-css2", "uax9"] &&
    (catalog.lookup "css-css2").any (·.title == "CSS & more")) "four indexes"
  let html := "<a id=\"section-2.3\"></a><p id=\"section-2.3-1\"></p><section id=\"appendix-A\"></section>"
  expect ((← anchors html .numbered) == ["section-2.3", "appendix-A"]) "numbered sections"
  fails (anchors (html ++ html) .numbered) "ambiguous"
  expect ((← anchors "1. Introduction\n  2. ignored\n3.4. item" .draft) == ["section-1", "section-3.4"]) "draft"
  let sample := "<h3 id=\"wire\">Wire</h3><pre>\n<code>x = &lt;y&gt;</code>\r\nz = %x41\n</pre>" ++
    "<h3 id=\"other\">Other</h3><pre>x = &lt;y&gt;</pre>"
  IO.FS.withTempDir fun root => do
    let path := (root / "sample.abnf").toString
    IO.FS.writeFile path "x = <y>\nz = %x41\n"
    expect ((← anchors sample .headings [("wire", path)]) == ["wire", "other"]) "complete block"
    fails (anchors sample .headings [("other", path)]) "excerpt differs"
    IO.FS.writeFile path "x = <y>\n"
    fails (anchors sample .headings [("wire", path)]) "excerpt differs"
  let parent := "<h2 id=a>A</h2><h2 id=b>B</h2>"
  let doc ← fixture
  let source := {doc.source with sha256 := ← digest parent}
  let ref : Reference := ⟨{source with url := "https://example.org/ref", sha256 := ← digest sample}, ["other"]⟩
  let run := fun (r : Reference) =>
    verify "parent" {doc with source, sourceRefs := [("ref", r)]}
      (fun url => pure (if url == source.url then parent else sample))
  run ref
  fails (run {ref with sections := ["missing"]}) "missing referenced sections"
  fails (run {ref with source := {ref.source with sha256 := repeated 64 '0'}}) "reference content changed"
  rejects (Ordered.parse "{\"section\":{\"items\":1,\"it\\u0065ms\":2}}") "duplicate"
  rejects (Ordered.parse "{\"x\":1,}") ""
  rejects (Ordered.parse "[1,]") ""
  rejects (Ordered.parse "{} []") ""
  let id := "hosts-(domains-and-ip-addresses)"
  let url := "https://url.spec.whatwg.org/commit-snapshots/" ++ repeated 40 'a' ++ "/"
  let urlDoc := {doc with source := {source with url}, sections := [(id, .classified "pending" "Classify")],
                          operations := [], outline := ← outlineHash [id]}
  IO.ofExcept (urlDoc.validate "whatwg-url" [] [] [])
  rejects (urlDoc.validate "whatwg-html" [] [] []) "snapshot"
  let result ← IO.ofExcept (measure "whatwg-url" urlDoc ∅ ∅)
  let report := detail "whatwg-url" "https://url.spec.whatwg.org/" urlDoc result ∅ ∅
  expect (report.contains (url ++ "#hosts-%28domains-and-ip-addresses%29")) "pinned WHATWG anchors"

private def targets : IO Unit := do
  let indexed : Target := ⟨"HTTP Semantics", "https://www.rfc-editor.org/rfc/rfc9110.html", ["std", "httpbis"]⟩
  let selected : Target := ⟨"OAuth security", "https://www.rfc-editor.org/rfc/rfc9700.html", []⟩
  let index := [("rfc9110", indexed)]
  let selections := [("rfc9700", selected)]
  let groups := [("identity", ["rfc9700", "rfc9110"])]
  let test := targetLists "2026-01-01"
  let catalog ← IO.ofExcept <| test index selections groups
  expect (catalog.groups.lookup "identity" == some ["rfc9700", "rfc9110"] &&
    catalog.groups.lookup "std" == some ["rfc9110"] && catalog.groups.lookup "httpbis" == some ["rfc9110"]) "groups"
  expect ((overview [] catalog.groups [] false).contains "0 of 2 documents have an inventory") "unique targets"
  expect ((overview [] catalog.groups [] true).contains "全 2 文書のうち 0 文書に棚卸し記録あり") "unique targets ja"
  let listing := targetList catalog []
  expect ((listing.splitOn "Not Started").length == 5 && listing.contains "RFC 9700 · OAuth security") "no credit"
  let mail : Target := ⟨"Internet Message Format", "https://www.rfc-editor.org/rfc/rfc5322.html", []⟩
  let tags : Target := ⟨"Tags for Identifying Languages", "https://www.rfc-editor.org/rfc/rfc5646.html", []⟩
  let formats ← IO.ofExcept <| test index [("rfc5322", mail), ("rfc5646", tags)]
    [("formats", ["rfc5322", "rfc5646"])]
  let rendered := targetList formats []
  expect (rendered.contains "mail, language tags" && rendered.contains "RFC 5322 · Internet Message Format" &&
    rendered.contains "RFC 5646 · Tags for Identifying Languages" &&
    (rendered.splitOn "Not Started").length == 5) "reference targets do not earn coverage"
  rejects (test index (selections ++ index) groups) "duplicate milestone target"
  rejects (test index (("other", selected) :: selections) groups) "duplicate target URL"
  for ids in [["rfc9700", "missing"], [], ["rfc9700", "rfc9700"]] do
    rejects (test index selections [("identity", ids)]) "identity"
  rejects (test index selections [("identity", ["rfc9110"])]) "rfc9700"
  rejects (test index [("rfc9700", {selected with groups := ["identity"]})] groups) "collections.json"
  rejects (test [("rfc9110", {indexed with groups := ["identity"]})] selections groups) "index groups"
  for group in ["std", "unknown"] do rejects (test index selections [(group, ["rfc9700"])]) group

#eval discard <| IO.FS.withIsolatedStreams sources
#eval targets

private def graphs : IO Unit := do
  let doc ← fixture
  let uses := [("uri", []), ("pointer", ["uri"]), ("core", ["pointer", "validation"]),
    ("validation", ["uri", "core"]), ("other", [])]
  let paths := dependentPaths (uses.map fun (key, deps) => (key, {doc with uses := deps}))
  expect ((← IO.ofExcept (paths "uri")) == [["uri", "pointer"], ["uri", "validation"], ["uri", "pointer", "core"]])
    "shortest path"
  expect ((← IO.ofExcept (paths "core")) == [["core", "validation"]]) "cycles"
  expect (← IO.ofExcept (paths "other")).isEmpty "unreferenced"
  rejects (paths "missing") "no inventory"
  let key := "whatwg-encoding"
  let url := "https://encoding.spec.whatwg.org/commit-snapshots/" ++ repeated 40 'a' ++ "/"
  let ref : Reference := ⟨{doc.source with url}, ["utf-8-decoder"]⟩
  let d := {doc with sourceRefs := [(key, ref)]}
  IO.ofExcept (d.validate "x" ["x"] ["x", key] [])
  expect ((← IO.ofExcept (dependentPaths [("x", d)] key)) == [[key, "x"]]) "reference consumers"
  let result ← IO.ofExcept (measure "x" d ∅ ∅)
  expect (result.score.status == "Not Started" &&
    (detail "x" d.source.url d result ∅ ∅).contains (url ++ "#utf-8-decoder")) "traceable without credit"
  rejects (d.validate "x" ["x"] [] []) "target without an inventory"
  rejects (d.validate "x" ["x", key] ["x", key] []) "target without an inventory"
  let bad := {ref with source := {ref.source with url := "https://encoding.spec.whatwg.org/"}}
  rejects ({d with sourceRefs := [(key, bad)]}.validate "x" ["x"] [key] []) "snapshot"

private def symbols : Symbols := Std.TreeMap.ofList (β := Symbol) [
  ("Requirement", ⟨"Spec/Test.lean", 1, false, []⟩), ("decide", ⟨"Impl/Test.lean", 2, false, []⟩),
  ("correct", ⟨"Impl/Test.lean", 3, true, ["decide", "Requirement"]⟩)]

private def hits : Hits := Std.TreeMap.ofList (β := Observation) [
  ("JsonPointer.root", ⟨2, true, false⟩), ("JsonPointer.nested", ⟨1, false, true⟩)]

private def proof : Operation := ⟨"A decision", ["rule"], .proved "decide" "Requirement" "correct"⟩

private def rule : Rule := {text := "A condition", spec := ["Requirement"]}

private def withRule (doc : Document) (r : Rule) (other := Section.classified "info" "Background") : Document :=
  {doc with sections := [("a", .rules [("rule", r)]), ("b", other)]}

private def validate (doc : Document) := doc.validate "x" ["x"] ["x"] ["JsonPointer"]

private def result (doc : Document) (observations := hits) : IO Result := do
  IO.ofExcept (validate doc)
  checkOutline "x" doc
  IO.ofExcept (measure "x" doc symbols observations)

private def inventory : IO Unit := do
  let doc ← fixture
  for rights in [{doc.rights with terms := " "}, {doc.rights with use := " "}] do
    rejects (validate {doc with rights}) "source terms"
  let heading := "## RFC 1234\n"
  IO.ofExcept (checkNotice "x" none heading)
  IO.ofExcept (checkNotice "x" (some "rfc-1234") heading)
  for bad in ["## Wrong", heading ++ heading] do rejects (checkNotice "x" (some "rfc-1234") bad) "third-party notice"
  let d := {doc with rights := {doc.rights with notice := some "rfc-1234"}}
  let before ← result doc
  expect ((← result d) == before) "notice does not earn credit"
  let report := detail "x" d.source.url d before ∅ ∅
  expect (report.contains "Example terms. Modeled syntax." && report.contains "THIRD_PARTY_NOTICES.md#rfc-1234") "notice link"
  rejects (validate {doc with excerpts := [("absent", "Interop/JsonPointer/keys.mjs")]}) "unknown excerpt section"
  for file in ["Interop/JsonPointer/keys.mjs", "Interop/../README.md", "/tmp/x"] do
    rejects (validate {doc with excerpts := [("a", file)]}) "declared Interop suite"
  fails (checkOutline "x" {doc with sections := doc.sections.take 1}) "section list"
  rejects ((Ordered.parse "{\"exclude\":\" \"}").bind Section.decode) "reason"
  rejects ((Ordered.parse "{\"info\":\"Intro\",\"pending\":\"x\"}").bind Section.decode) "reason"
  rejects ((Ordered.parse "{\"text\":\"x\",\"spec\":[]}").bind Rule.decode) "empty"
  rejects ((Ordered.parse "{\"text\":\"x\",\"gap\":null}").bind Rule.decode) "null"
  rejects ((Ordered.parse "{\"text\":\"x\",\"requirements\":[\"a\"],\"proof\":\"p\"}").bind Operation.decode) "incomplete"
  rejects (validate (withRule doc rule (.rules [("rule", rule)]))) "duplicate"
  rejects (validate (withRule doc {rule with spec := [], gap := some "gap"})) "partial"
  rejects (validate (withRule doc {rule with internal := some " "})) "exclusion"
  rejects (validate {doc with operations := [("op", {proof with requirements := ["other"]})]}) "unknown requirement"
  rejects (validate {doc with pendingSections := ["a"]}) "pending sections"
  for ids in [[], ["a", "a"], ["a", "missing"]] do
    rejects (validate {doc with scopes := [("Invalid", ids)]}) "invalid section scope"

private def evidence : IO Unit := do
  let doc ← fixture
  let spec := withRule doc rule
  let proved := {spec with operations := [("decide", proof)]}
  let test := fun d => measure "x" d symbols hits
  rejects (test (withRule doc {rule with spec := ["Missing"]})) "Missing"
  rejects (test (withRule doc {rule with spec := ["decide"]})) "Spec evidence"
  let badProof := {proof with evidence := .proved "decide" "Requirement" "decide"}
  rejects (test {spec with operations := [("decide", badProof)]}) "theorem"
  let other := withRule doc rule (.rules [("other", {text := "Unrelated condition"})])
  rejects (test {other with operations := [("decide", {proof with requirements := ["other"]})]}) "not linked"
  for name in ["decide", "Requirement"] do
    let decl : Symbol := ⟨"Impl/Test.lean", 3, true, [name]⟩
    rejects (measure "x" proved (symbols.insert "correct" decl) hits) "both"
  let candidate := {doc with operations := [("decide", {proof with evidence := .candidate "decide"})]}
  expect ((← result candidate).score.impl == (0, 1)) "candidate not credited"
  let empty := withRule {doc with operations := []} {rule with internal := some "No observable output"}
  let s := (← result empty).score
  expect (s.status == "Formalized" && (metrics s).drop 1 == ["—", "—"]) "empty denominators"
  expect ((← result doc).score.status == "Not Started") "initial stage"
  let gap := (← result (withRule doc {rule with gap := some "Only some inputs"})).score
  expect (gap.status == "In Progress" && gap.spec == (0, 1) && gap.partial == 1) "partial evidence"
  expect ((← result spec).score.status == "Formalized") "formalized"
  let compared := {proved with comparisons := [("JsonPointer", "Example comparison")]}
  let tested := {rule with pbt := ["JsonPointer.root", "JsonPointer.nested"]}
  let full := withRule compared tested
  rejects (measure "x" full symbols ∅) "observations missing"
  let zero := (← result full (hits.insert "JsonPointer.nested" ⟨0, false, true⟩)).score
  expect (zero.status == "Formalized" && zero.interop == (0, 1) && zero.byPeer.total == 0) "zero hits"
  expect ((← result full).score.status == "Interop Tested") "all comparisons"
  let awaiting := withRule compared tested (.classified "pending" "Needs review")
  let pending ← result {awaiting with scopes := [("All", ["a", "b"])]}
  expect (pending.score.status == "In Progress" && metrics pending.score == ["?", "?", "?"] &&
    metrics pending.scopes.head!.2 == ["?", "?", "?"]) "pending scope"
  let cross := {proof with requirements := ["rule", "other"]}
  let ops := [("decide", cross), ("outside", {text := "Open", requirements := ["other"] : Operation})]
  let withScope := withRule compared tested (.rules [("other", {text := "Unreviewed operation"})])
  let withScope := {withScope with operations := ops, scopes := [("One", ["a"])], pendingSections := ["c"], outline := ← outlineHash ["a", "b", "c"]}
  let view ← result withScope
  expect (view.score.pending == 1 && view.score.status == "In Progress" && view.score.impl == (1, 2) &&
    metrics view.score == ["?", "?", "?"] && view.scopes.head!.2.status == "Interop Tested" &&
    metrics view.scopes.head!.2 == List.replicate 3 "1/1 (100.0%)") "section scope boundary"
  fails (checkOutline "x" {withScope with pendingSections := []}) "section list changed"
  let both := withRule compared tested (.rules [("other", {rule with pbt := ["JsonPointer.root"]})])
  let both := {both with operations := [("decide", cross)], scopes := [("Left", ["a"]), ("Right", ["b"]), ("Both", ["a","b"])]}
  let overlap ← result both
  expect (overlap.score.byPeer == ⟨1, 0, 1⟩ && overlap.score.impl == (1, 1)) "overlap totals"
  for (name, scope) in overlap.scopes do
    expect (scope.impl == (1, 1) && scope.byPeer.total == scope.interop.1 &&
      scope.byPeer.combined == (if name == "Right" then 0 else 1)) "cross-section operation"
  let md := overview [("x", both.name)] [("std", ["x"])] [("x", overlap)] false
  expect (md.contains "1 of 1 " && md.contains "2 requirements · 1 ") "one milestone"
  expect ((← IO.ofExcept (find [("x", both)] "correct")).length == 2) "find operation proof"

#eval graphs
#eval inventory
#eval evidence

private def observations : IO Unit := do
  let peer : Peer := ⟨none, some "reference", [("ok", 2)]⟩
  let run : Run := ⟨"test", "v24", 1, [peer]⟩
  rejects (hitsByTest [run]) "sample count"
  let valid := {run with samples := 2}
  rejects (hitsByTest [valid, valid]) "duplicate"
  for model in [none, some " "] do
    rejects (hitsByTest [{valid with peers := [{peer with model}]}]) "implementation"
  let decode := fun raw => (Ordered.parse raw).bind Run.decode
  rejects (decode r#"{"suite":"test","node":"v24","samples":2,"peers":[{"fixture":"case","hits":{"x":1}}]}"#)
    "fixture"
  for count in ["true", "1.0", "-1"] do
    rejects (decode (r#"{"suite":"test","node":"v24","samples":2,"peers":[{"model":"example","hits":{"x":"# ++
      count ++ "}}]}")) ""
  let repeatedPeer := {peer with model := none, implementation := some "library"}
  rejects (hitsByTest [{valid with peers := [peer, repeatedPeer]}]) "duplicate observation"
  let peers : List Peer := [⟨some "library", none, [("root", 2)]⟩, ⟨none, some "decoder", [("nested", 1)]⟩,
    ⟨some "library", some "decoder", [("slash", 2)]⟩]
  let runs := [{valid with suite := "JsonPointer", peers}]
  let observed ← IO.ofExcept (hitsByTest runs)
  let rows := observed.keys.map fun key =>
    ((key.dropPrefix "JsonPointer.").copy, {text := "Single", pbt := [key] : Rule})
  let doc ← fixture
  let d := {doc with comparisons := [("JsonPointer", "Example")]}
  let d := withRule d {text := "Multiple", pbt := ["JsonPointer.root", "JsonPointer.nested"]} (.rules rows)
  let r ← result d observed
  expect (r.score.interop == (4, 4) && r.score.byPeer == ⟨1, 1, 2⟩) "peer partition"
  let report := detail "x" d.source.url d r symbols observed
  let table := comparisons "" runs
  for key in observed.keys do
    expect (report.contains s!"comparisons.md#obs-{key}" && table.contains s!"id=\"obs-{key}\"") "observation link"
  expect (table.contains "Independent model · decoder" && table.contains "Implementation · library") "peer names"

private def dashboard : IO Unit := do
  let groups := [("std", ["a", "b", "c", "d"]), ("whatwg", ["b", "e"])]
  let titles := [("a", "A & <B>"), ("b", "B"), ("c", "C")]
  let a : Result := ⟨⟨"In Progress", 0, 0, (1,4), (0,0), (0,4), {}⟩, []⟩
  let b : Result := ⟨⟨"Formalized", 0, 0, (1,1), (0,1), (0,1), {}⟩, []⟩
  let c : Result := ⟨⟨"Not Started", 1, 0, (0,0), (0,0), (0,0), {}⟩, []⟩
  let results := [("a", a), ("b", b), ("c", c)]
  for ja in [false, true] do
    let md := overview titles groups results ja
    let base := "docs/progress/dashboard" ++ if ja then ".ja" else ""
    expect (md.contains (if ja then "全 5 文書のうち 3 文書" else "3 of 5 documents") &&
      md.contains s!"srcset=\"{base}.compact.svg\"" && md.contains s!"src=\"{base}.svg\"") "README images"
    for compact in [false, true] do
      let svg := chart titles groups results ja compact
      let width := if compact then "400" else "800"
      let labels ← IO.Process.run {cmd := "xmlstarlet", args := #["sel", "-T", "-t", "-m",
        "//*[local-name()='text']", "-v", ".", "-n"]} svg
      let items := labels.lines.toList.map (·.copy)
      expect (svg.contains s!"width=\"{width}\"" && svg.contains "prefers-color-scheme:dark" &&
        items.contains (if ja then "2 / 4 着手済み" else "2 / 4 started") &&
        items.idxOf "B" < items.idxOf "A & <B>" && items.contains "A & <B>" && items.count "?" == 3 &&
        items.count "—" == 1 && items.contains "25.0%" && items.contains "0%") "chart labels"
      let bars ← IO.Process.run {cmd := "xmlstarlet", args := #["sel", "-T", "-t", "-m",
        "//*[@class='spec']", "-v", "@width", "-n"]} svg
      expect (bars == (if compact then "54.0000\n13.5000\n" else "96.0000\n24.0000\n")) "measured bars"
  let extra := (List.range limit).map fun i => s!"extra{i}"
  let titles := titles ++ extra.map (fun k => (k, k))
  let results := results ++ extra.map (fun k => (k, a))
  let selected := featured titles results
  expect (selected.length == limit && selected.head!.1 == "b" && (selected.lookup "c").isNone) "chart limit"
  let md := overview titles groups results false
  expect (md.contains s!"first {limit} documents" && md.contains "[C](docs/progress/c.md)") "complete README tables"
  let delta := changes [("a", b.score)] [("a", a.score), ("gone", c.score)]
  expect (delta.contains "1/4 (25.0%) → 1/1 (100.0%)" && delta.contains "gone | Removed") "CI summary changes"

private def publishing : IO Unit := do
  IO.FS.withTempDir fun root => do
    let file := reportDir ++ "/new.md"
    let files := [(file, "generated")]
    fails (publish files false root) "stale reports"
    expect (!(← (root / file).pathExists)) "check leaves missing reports untouched"
    publish files true root
    publish files false root
    IO.FS.writeFile (root / file) "stale"
    fails (publish files false root) "stale reports"
    expect ((← IO.FS.readFile (root / file)) == "stale") "check never rewrites reports"
    publish files true root
    expect ((← IO.FS.readFile (root / file)) == "generated") "write updates a stale report"
    fails (publish [] true root) "untracked report"
  let header := "| Comparison | Result | Scope |"
  let report := header ++ "\nInterop suites: 2 passed, 0 skipped, 0 failed\n"
  expect ((← IO.ofExcept (suiteReport ("build log\n" ++ report) 2)) == report) "build log"
  rejects (suiteReport report 3) "incomplete"
  rejects (suiteReport (report.replace "0 skipped" "1 skipped") 2) "incomplete"
  rejects (suiteReport (report ++ report) 2) "one suite"
  let markers := startMarker ++ endMarker
  for bad in ["", endMarker ++ startMarker, markers ++ markers, endMarker ++ markers] do
    rejects (updateReadme "README" bad "new") "single pair"
  expect ((← IO.ofExcept (updateReadme "README" ("abc" ++ markers ++ "def") "new")) ==
    "abc" ++ startMarker ++ "\nnew\n" ++ endMarker ++ "def") "preserve handwritten content"

#eval observations
#eval dashboard
#eval discard <| IO.FS.withIsolatedStreams publishing
