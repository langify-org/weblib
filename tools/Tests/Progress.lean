import Progress.Publish
import Progress.Refresh

/-! Offline regression tests for edition selection, kernel-checked `↔`
decision evidence, observations, scopes, presentation, and CLI failure paths. -/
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
                          outline := ← outlineHash [id]}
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
  ("Requirement", {file := "Spec/Test.lean", line := 1, module := "Test", «theorem» := false, typeRefs := []}),
  ("Helper", {file := "Spec/Test.lean", line := 4, module := "Test", «theorem» := false, typeRefs := []}),
  ("JsonRpc.Compliant", {file := "Spec/JsonRpc.lean", line := 1, module := "JsonRpc", «theorem» := false, typeRefs := []}),
  ("Utf8.Valid", {file := "Spec/Utf8.lean", line := 1, module := "Utf8", «theorem» := false, typeRefs := []}),
  ("Utf8.invalid_iff", {
    file := "Spec/Utf8.lean", line := 2, module := "Utf8", «theorem» := true,
    typeRefs := ["String.fromUTF8?", "Utf8.Valid"],
    iff := some ⟨["Not", "Utf8.Valid"], ["Eq", "String.fromUTF8?", "Option.none"], [], false⟩
  }),
  ("root_thm", {file := "Spec/Test.lean", line := 8, module := "Test", «theorem» := true, typeRefs := ["Requirement"]}),
  ("alt_thm", {file := "Spec/Test.lean", line := 9, module := "Test", «theorem» := false, typeRefs := []}),
  ("alt_witness", {file := "Spec/Test.lean", line := 10, module := "Test", «theorem» := true, typeRefs := ["Helper"]}),
  ("foreign_thm", {file := "Spec/JsonRpc.lean", line := 2, module := "JsonRpc", «theorem» := true, typeRefs := ["JsonRpc.Compliant"]}),
  ("decide", {file := "Decide/TestDecide.lean", line := 2, module := "TestDecide", «theorem» := false, typeRefs := []}),
  ("decideHelper", {file := "Decide/TestDecide.lean", line := 5, module := "TestDecide", «theorem» := false, typeRefs := []}),
  ("decide_iff", {
    file := "Decide/TestDecide.lean", line := 3, module := "TestDecide", «theorem» := true,
    typeRefs := ["decide", "Requirement"],
    iff := some ⟨["Eq", "decide", "Bool.true"], ["Requirement"], [], false⟩
  }),
  ("cert_iff", {
    file := "Decide/TestDecide.lean", line := 6, module := "TestDecide", «theorem» := true,
    typeRefs := ["decide", "Requirement"],
    iff := some ⟨["Eq", "decide", "Bool.true"], ["Requirement"], ["Covered g n"], false⟩
  }),
  ("one_way", {
    file := "Decide/TestDecide.lean", line := 7, module := "TestDecide", «theorem» := true,
    typeRefs := ["decide", "Requirement"], iff := none
  }),
  ("vacuous_iff", {
    file := "Decide/TestDecide.lean", line := 8, module := "TestDecide", «theorem» := true,
    typeRefs := ["decide", "Requirement"],
    iff := some ⟨["Eq", "decide", "Bool.true"], ["Requirement"], ["False"], true⟩
  }),
  ("piggyback_iff", {
    file := "Decide/TestDecide.lean", line := 9, module := "TestDecide", «theorem» := true,
    typeRefs := ["decide", "Requirement"],
    iff := some ⟨["And", "decide", "Requirement"], ["Requirement"], [], false⟩
  }),
  ("leaked_iff", {
    file := "Decide/TestDecide.lean", line := 10, module := "TestDecide", «theorem» := true,
    typeRefs := ["decide", "Requirement", "decideHelper"],
    iff := some ⟨["Eq", "decide", "Bool.true"], ["And", "Requirement", "decideHelper"], [], false⟩
  })]

private def approvedPeers : ReviewedPeers := [
  ("nlohmann-json", ⟨"nlohmann/json", "https://github.com/nlohmann/json", "MIT", "Interop/JsonPointer/peer.nix", ["JsonPointer"]⟩)]

private def hits : Hits := Std.TreeMap.ofList (β := Observation) [
  ("JsonPointer.root", ⟨2, true, false, ["nlohmann-json"]⟩),
  ("JsonPointer.nested", ⟨1, false, true, []⟩)]

private def decision : Decision := ⟨"decide", "Requirement", "decide_iff"⟩

private def rule : Rule := {text := "A condition", spec := ["Requirement"]}

private def withRule (doc : Document) (r : Rule) (other := Section.classified "info" "Background") : Document :=
  {doc with modules := ["Test", "TestDecide"], decisions := [("decide", decision)],
            sections := [("a", .rules [("rule", r)]), ("b", other)]}

private def validate (doc : Document) := doc.validate "x" ["x"] ["x"] ["JsonPointer"] approvedPeers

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
  rejects ((Ordered.parse "{\"function\":\"f\",\"spec\":\"C\"}").bind Decision.decode) "iff"
  rejects ((Ordered.parse "{\"function\":\"f\",\"spec\":\"C\",\"iff\":\"p\",\"extra\":1}").bind Decision.decode) "extra"
  rejects (validate (withRule doc rule (.rules [("rule", rule)]))) "duplicate"
  rejects (validate (withRule doc {rule with spec := [], gap := some "gap"})) "partial"
  rejects (validate (withRule doc {rule with internal := some " "})) "exclusion"
  rejects (validate {doc with pendingSections := ["a"]}) "pending sections"
  for ids in [[], ["a", "a"], ["a", "missing"]] do
    rejects (validate {doc with scopes := [("Invalid", ids)]}) "invalid section scope"
  let specDoc := withRule doc rule
  rejects (validate {specDoc with decisions := [("d1", decision), ("d2", decision)]}) "duplicate decision"
  rejects (validate (withRule doc {text := "UI prompt", exclude := some "Host UI", spec := ["Requirement"]})) "excluded rule"
  rejects (validate (withRule doc {text := "UI prompt", exclude := some " "})) "excluded rule"
  rejects (validate {doc with sections := [("a", .rules [("ui", {text := "UI prompt", exclude := some "Host UI"})])]})
    "section level"
  let mixed := {specDoc with sections := [("a", .rules [("rule", rule), ("ui", {text := "UI prompt", exclude := some "Host UI"})]),
                                          ("b", .classified "info" "Background")]}
  let mixedRes ← result mixed
  expect (mixedRes.score.excluded == 1 && mixedRes.score.spec == (1, 1) && mixedRes.score.status == "Formalized")
    "rule-level exclude stays out of denominator"
  expect ((detail "x" mixed.source.url mixed mixedRes symbols ∅).contains "Excluded requirements 1" &&
    (detail "x" mixed.source.url mixed mixedRes symbols ∅).contains "| Excluded | Host UI |") "excluded report row"
  rejects (decodePeers (.scalar .null) ["JsonPointer"]) "expected a list"
  let badPeerJson := r#"[{"id":"bad","name":"Bad","url":"https://example.org/","license":"MIT","pin":"flake.lock","suites":["Unknown"]}]"#
  rejects ((Ordered.parse badPeerJson).bind (decodePeers · ["JsonPointer"])) "suite grants"
  let div : Divergence := ⟨"nlohmann-json", "a", "bug", "/~0", "root_thm", "Peer quirk"⟩
  let divJson := r#"{"peer":"nlohmann-json","section":"a","kind":"bug","input":"/~0","theorem":"root_thm","note":"Peer quirk"}"#
  expect ((← IO.ofExcept ((Ordered.parse divJson).bind Divergence.decode)) == div) "decode divergence"
  rejects ((Ordered.parse r#"{"peer":"nlohmann-json","section":"a","theorem":"root_thm","note":"Peer quirk"}"#).bind Divergence.decode) "kind"
  rejects (validate {specDoc with divergences := [div]}) "not used by any declared comparison"
  let withDiv := {specDoc with comparisons := [("JsonPointer", "Keys")], divergences := [div]}
  IO.ofExcept (validate withDiv)
  IO.ofExcept (validate {withDiv with divergences := [{div with kind := "contract"}]})
  IO.ofExcept (validate {withDiv with divergences := [div, {div with input := "/~1"}]})
  rejects (validate {withDiv with divergences := [div, div]}) "duplicate divergence"
  rejects (validate {withDiv with divergences := [{div with peer := "missing"}]}) "unknown reviewed peer"
  rejects (validate {withDiv with divergences := [{div with clause := "b"}]}) "must contain rules"
  rejects (validate {withDiv with divergences := [{div with kind := "other"}]}) "bug or contract"
  for badInput in ["", "   ", "a\x00b", "a\nb"] do
    rejects (validate {withDiv with divergences := [{div with input := badInput}]}) "divergence input"

private def evidence : IO Unit := do
  let doc ← fixture
  let spec := withRule doc rule
  let test := fun d => measure "x" d symbols hits
  rejects (test (withRule doc {rule with spec := ["Missing"]})) "Missing"
  rejects (test (withRule doc {rule with spec := ["decide"]})) "Spec evidence"
  rejects (test (withRule doc {rule with spec := ["root_thm"]})) "include a definition"
  let abnfLike := {doc with modules := ["Test"], uses := [],
                            sections := [("a", .rules [("rule", {text := "Grammar", spec := ["JsonRpc.Compliant"]})])]}
  rejects (measure "rfc5234" abnfLike symbols hits) "outside declared modules and uses"
  let depDoc := {doc with modules := ["JsonRpc"],
                          sections := [("a", .rules [("r", {text := "Base", spec := ["JsonRpc.Compliant"]})])]}
  let consumer := {spec with uses := ["rpc"],
                             sections := [("a", .rules [("rule", {rule with spec := ["Requirement", "JsonRpc.Compliant"]})])]}
  expect ((← IO.ofExcept (measure "x" consumer symbols hits [("rpc", depDoc)])).score.spec == (1, 1))
    "inherited uses modules"
  rejects (test (withRule doc {rule with spec := ["Requirement", "Utf8.invalid_iff"]}))
    "outside declared modules and uses"
  let utf8Dec : Decision := ⟨"String.fromUTF8?", "Requirement", "root_thm"⟩
  rejects (test {spec with decisions := [("decode", utf8Dec)]}) "missing Lean function String.fromUTF8?"
  let utf8Doc := {doc with modules := ["Utf8"],
                           sections := [("a", .rules [("rule", {text := "UTF-8", spec := ["Utf8.Valid"]})])],
                           decisions := [("decode", ⟨"String.fromUTF8?", "Utf8.Valid", "Utf8.invalid_iff"⟩)]}
  expect ((← IO.ofExcept (measure "rfc3629" utf8Doc symbols hits)).score.spec == (1, 1))
    "rfc3629 built-in function allowed in scope"
  let utf8Consumer := {spec with uses := ["rfc3629"],
                                 sections := [("a", .rules [("rule", {text := "UTF-8 consumer", spec := ["Requirement", "Utf8.Valid", "Utf8.invalid_iff"]})])],
                                 decisions := [("decode", ⟨"String.fromUTF8?", "Utf8.Valid", "Utf8.invalid_iff"⟩)]}
  expect ((← IO.ofExcept (measure "x" utf8Consumer symbols hits [("rfc3629", utf8Doc)])).score.spec == (1, 1))
    "uses rfc3629 grants UTF-8 built-ins and Utf8 module"
  -- Kernel ↔ decision checks: reject one-way, vacuous, piggybacked, Decide-leaking, and missing decisions.
  rejects (test {spec with decisions := [("d", ⟨"decide", "Requirement", "decide"⟩)]}) "theorem"
  rejects (test {spec with decisions := [("d", ⟨"decide", "Helper", "decide_iff"⟩)]}) "not linked to a tracked requirement"
  rejects (test {spec with decisions := [("d", ⟨"decide", "Requirement", "one_way"⟩)]}) "bidirectional equivalence"
  rejects (test {spec with decisions := [("d", ⟨"decide", "Requirement", "vacuous_iff"⟩)]}) "vacuous or unreferenced Prop"
  rejects (test {spec with decisions := [("d", ⟨"decide", "Requirement", "piggyback_iff"⟩)]}) "must separate"
  rejects (test {spec with decisions := [("d", ⟨"decide", "Requirement", "leaked_iff"⟩)]}) "must separate"
  rejects (test {spec with decisions := []}) "register audited ↔ decisions for Decide modules"
  let specOnly := {doc with modules := ["Test"], comparisons := [("JsonPointer", "Keys")],
                            sections := [("a", .rules [("rule", {rule with pbt := ["JsonPointer.root"]})])]}
  rejects (test specOnly) "Interop coverage requires audited ↔ decisions"
  let certDoc := {spec with decisions := [("cert", ⟨"decide", "Requirement", "cert_iff"⟩)]}
  let certRes ← result certDoc
  let certMd := detail "x" certDoc.source.url certDoc certRes symbols hits
  expect (certMd.contains "## Verified decision procedures" && certMd.contains "| `Covered g n` |")
    "surface explicit domain certificate premise"
  expect (codeCell "x = <a date>\\r\\n" == "`x = <a date>\\r\\n`" &&
    codeCell "a|b" == "`a\\|b`" &&
    codeCell "a`b" == "``a`b``" &&
    codeCell "`a`" == "`` `a` ``" &&
    codeCell "a/b;x=\"\\\\\";charset=z" == "`a/b;x=\"\\\\\";charset=z`") "codeCell escaping"
  let divOk := {spec with comparisons := [("JsonPointer", "Keys")],
                          divergences := [⟨"nlohmann-json", "a", "bug", "x = <a date>\\r\\n", "root_thm", "Strict case"⟩,
                                          ⟨"nlohmann-json", "a", "contract", "a|b `c`", "alt_witness", "Compat case"⟩]}
  let divRes ← result divOk
  expect (divRes.score.peers == 1 && divRes.score.bugs == 1 && divRes.score.contracts == 1)
    "divergence counts on Score"
  let divReport := detail "x" divOk.source.url divOk divRes symbols hits
  expect (divReport.contains "### Peer divergences and contract boundaries" &&
    divReport.contains "| Peer | § | Kind | Minimal input | Spec witness | Observed difference |" &&
    divReport.contains "| `nlohmann-json` | [a](https://example.org/#a) | Peer bug | `x = <a date>\\r\\n` | [`root_thm`](../../Spec/Test.lean#L8) | Strict case |" &&
    divReport.contains "| `nlohmann-json` | [a](https://example.org/#a) | Separate contract | `` a\\|b `c` `` | [`alt_witness`](../../Spec/Test.lean#L10) | Compat case |")
    "render peer divergences table"
  rejects (test {divOk with divergences := [⟨"nlohmann-json", "a", "bug", "x", "foreign_thm", "Out of scope"⟩]})
    "outside declared modules and uses"
  rejects (test {divOk with divergences := [⟨"nlohmann-json", "a", "bug", "x", "decide_iff", "Decide theorem"⟩]})
    "must live in Spec"
  let empty := withRule doc {rule with internal := some "No observable output"}
  let s := (← result empty).score
  expect (s.status == "Formalized" && metrics s == ["1/1 (100.0%)", "—"]) "empty Interop denominator"
  expect ((← result doc).score.status == "Not Started") "initial stage"
  let gap := (← result { (withRule doc {rule with gap := some "Only some inputs"}) with modules := ["Test"], decisions := [] }).score
  expect (gap.status == "In Progress" && gap.spec == (0, 1) && gap.partial == 1) "partial evidence"
  expect ((← result spec).score.status == "Formalized") "formalized"
  let compared := {spec with comparisons := [("JsonPointer", "Example comparison")]}
  let tested := {rule with pbt := ["JsonPointer.root", "JsonPointer.nested"]}
  let full := withRule compared tested
  rejects (measure "x" full symbols ∅) "observations missing"
  let zero := (← result full (hits.insert "JsonPointer.nested" ⟨0, false, true, []⟩)).score
  expect (zero.status == "Formalized" && zero.interop == (0, 1) && zero.byPeer.total == 0) "zero hits"
  expect ((← result full).score.status == "Interop Tested") "all comparisons"
  let modelOnly := withRule compared {rule with pbt := ["JsonPointer.nested"]}
  let modelScore := (← result modelOnly).score
  expect (modelScore.status == "Formalized" && modelScore.interop == (0, 1) && modelScore.byPeer == ⟨0, 1, 0⟩)
    "model-only observations earn no Interop credit"
  let awaiting := withRule compared tested (.classified "pending" "Needs review")
  let pending ← result {awaiting with scopes := [("All", ["a", "b"])]}
  expect (pending.score.status == "In Progress" && metrics pending.score == ["?", "?"] &&
    metrics pending.scopes.head!.2 == ["?", "?"]) "pending scope"
  let withScope := withRule compared tested (.rules [("other", {text := "Unmodeled clause"})])
  let withScope := {withScope with scopes := [("One", ["a"])], pendingSections := ["c"], outline := ← outlineHash ["a", "b", "c"]}
  let view ← result withScope
  expect (view.score.pending == 1 && view.score.status == "In Progress" &&
    metrics view.score == ["?", "?"] && view.scopes.head!.2.status == "Interop Tested" &&
    metrics view.scopes.head!.2 == ["1/1 (100.0%)", "1/1 (100.0%)"]) "section scope boundary"
  fails (checkOutline "x" {withScope with pendingSections := []}) "section list changed"
  let both := withRule compared tested (.rules [("other", {rule with pbt := ["JsonPointer.root"]})])
  let both := {both with scopes := [("Left", ["a"]), ("Right", ["b"]), ("Both", ["a", "b"])]}
  let overlap ← result both
  expect (overlap.score.byPeer == ⟨1, 0, 1⟩ && overlap.score.peers == 1) "overlap totals"
  let md := overview [("x", both.name)] [("std", ["x"])] [("x", overlap)] false [("x", both)] 1
  expect (md.contains "1 of 1 documents" && md.contains "2/2 requirements formalized" &&
    md.contains "1 peer · 0 divergences") "overview milestone summary"
  expect ((← IO.ofExcept (find [("x", both)] "decide_iff")).length == 1) "find decision proof"

#eval graphs
#eval inventory
#eval evidence

private def observations : IO Unit := do
  let peer : Peer := ⟨[], none, some "reference", [("ok", 2)]⟩
  let run : Run := ⟨"test", "v24", 1, [peer]⟩
  rejects (hitsByTest approvedPeers [run]) "sample count"
  let valid := {run with samples := 2}
  rejects (hitsByTest approvedPeers [valid, valid]) "duplicate"
  for model in [none, some " "] do
    rejects (hitsByTest approvedPeers [{valid with peers := [{peer with model}]}]) "implementation"
  rejects (hitsByTest approvedPeers [{valid with suite := "JsonPointer", peers := [{peer with peers := ["nlohmann-json"]}]}])
    "model-only"
  rejects (hitsByTest approvedPeers [{valid with suite := "JsonPointer", peers := [{peer with model := none, implementation := some "lib"}]}])
    "list reviewed peer IDs"
  rejects (hitsByTest approvedPeers [{valid with suite := "JsonPointer", peers := [⟨["unreviewed"], some "lib", none, [("ok", 1)]⟩]}])
    "unreviewed peer"
  rejects (hitsByTest approvedPeers [{valid with suite := "Other", peers := [⟨["nlohmann-json"], some "lib", none, [("ok", 1)]⟩]}])
    "not approved for suite"
  rejects (hitsByTest approvedPeers [valid] true) "unused peer grant"
  let zeroGrant : List Peer := [⟨["nlohmann-json"], some "library", none, [("root", 0)]⟩]
  rejects (hitsByTest approvedPeers [{valid with suite := "JsonPointer", peers := zeroGrant}] true)
    "unused peer grant"
  let decode := fun raw => (Ordered.parse raw).bind Run.decode
  rejects (decode r#"{"suite":"test","node":"v24","samples":2,"peers":[{"fixture":"case","hits":{"x":1}}]}"#)
    "fixture"
  for count in ["true", "1.0", "-1"] do
    rejects (decode (r#"{"suite":"test","node":"v24","samples":2,"peers":[{"model":"example","hits":{"x":"# ++
      count ++ "}}]}")) ""
  let repeatedPeer := {peer with peers := ["nlohmann-json"], model := none, implementation := some "library"}
  rejects (hitsByTest approvedPeers [{valid with suite := "JsonPointer", peers := [peer, repeatedPeer]}]) "duplicate observation"
  let peers : List Peer := [⟨["nlohmann-json"], some "library", none, [("root", 2)]⟩, ⟨[], none, some "decoder", [("nested", 1)]⟩,
    ⟨["nlohmann-json"], some "library", some "decoder", [("slash", 2)]⟩]
  let runs := [{valid with suite := "JsonPointer", peers}]
  let observed ← IO.ofExcept (hitsByTest approvedPeers runs true)
  let rows := observed.keys.map fun key =>
    ((key.dropPrefix "JsonPointer.").copy, {text := "Single", spec := ["Requirement"], pbt := [key] : Rule})
  let doc ← fixture
  let d := {doc with comparisons := [("JsonPointer", "Example")]}
  let d := withRule d {text := "Multiple", spec := ["Requirement"], pbt := ["JsonPointer.root", "JsonPointer.nested"]} (.rules rows)
  let r ← result d observed
  expect (r.score.interop == (3, 4) && r.score.byPeer == ⟨1, 1, 2⟩ && r.score.peers == 1)
    "peer partition excludes model-only from Interop"
  let report := detail "x" d.source.url d r symbols observed
  let table := comparisons "| Comparison | Result | Scope |" runs
  for key in observed.keys do
    expect (report.contains s!"comparisons.md#obs-{key}" && table.contains s!"id=\"obs-{key}\"") "observation link"
  expect (table.contains "## Published and differential runs" &&
    table.contains "<details>\n<summary>Per-observation hit counts by suite and peer</summary>\n\n" &&
    table.contains "\n\n</details>" &&
    table.contains "Independent model · decoder" &&
    table.contains "Implementation (`nlohmann-json`) · library") "comparisons layout and peer names"

private def dashboard : IO Unit := do
  let groups := [("std", ["a", "b", "c", "d"]), ("whatwg", ["b", "e"])]
  let titles := [("a", "A & <B>"), ("b", "B"), ("c", "C")]
  let a : Result := ⟨⟨"In Progress", 0, 0, 0, (1, 4), (0, 4), 0, 0, 0, {}⟩, []⟩
  let b : Result := ⟨⟨"Interop Tested", 0, 0, 0, (1, 1), (1, 1), 2, 1, 3, ⟨1, 0, 0⟩⟩, []⟩
  let cScope : Score := ⟨"Formalized", 0, 0, 0, (3, 3), (2, 3), 4, 0, 0, ⟨2, 0, 0⟩⟩
  let c : Result := ⟨⟨"In Progress", 5, 0, 0, (3, 3), (2, 3), 4, 0, 0, ⟨2, 0, 0⟩⟩, [("§5", cScope)]⟩
  let legacyJson := r#"{"status":"Interop Tested","pending":0,"partial":0,"spec":[1,1],"impl":[1,1],"interop":[1,1],"byPeer":{"implementation":1,"model":0,"combined":0}}"#
  let legacyScore : Score ← IO.ofExcept (Json.parse legacyJson >>= fromJson?)
  expect (legacyScore.spec == (1, 1) && legacyScore.interop == (1, 1) && legacyScore.peers == 0)
    "backward-compatible Score decoding ignoring legacy impl field"
  let results := [("a", a), ("b", b), ("c", c)]
  -- Scopes of pending documents surface directly in featured chart rows!
  let selected0 := featured titles results
  expect (selected0.head!.key == "c:§5" && selected0.head!.title == "C · §5") "pending document expands active scopes"
  for ja in [false, true] do
    let md := overview titles groups results ja [] 4
    let base := "docs/progress/dashboard" ++ if ja then ".ja" else ""
    expect (md.contains (if ja then "全 5 文書のうち 3 文書" else "3 of 5 documents") &&
      !md.contains "<summary>Counts and reports by document</summary>" &&
      !md.contains "<summary>文書別の件数と詳細レポート</summary>" &&
      md.contains s!"srcset=\"{base}.compact.svg\"" && md.contains s!"src=\"{base}.svg\"") "README open table and images"
    for compact in [false, true] do
      let svg := chart titles groups results ja compact
      let width := if compact then "400" else "800"
      let labels ← IO.Process.run {cmd := "xmlstarlet", args := #["sel", "-T", "-t", "-m",
        "//*[local-name()='text']", "-v", ".", "-n"]} svg
      let items := labels.lines.toList.map (·.copy)
      expect (svg.contains s!"width=\"{width}\"" && svg.contains "prefers-color-scheme:dark" &&
        !items.contains "Impl" && items.contains "Spec" && items.contains "Interop" &&
        items.idxOf "C · §5" < items.idxOf "B" && items.idxOf "B" < items.idxOf "A & <B>" &&
        items.contains "25.0%" && items.contains "0%") "chart labels without Impl"
      let bars ← IO.Process.run {cmd := "xmlstarlet", args := #["sel", "-T", "-t", "-m",
        "//*[@class='spec']", "-v", "@width", "-n"]} svg
      expect (bars.lines.toList.length == 4) "top summary + 3 row spec bars"
  let extra := (List.range limit).map fun i => s!"extra{i}"
  let titlesMany := titles ++ extra.map (fun k => (k, k))
  let unassigned : Result := ⟨⟨"Not Started", 1, 0, 0, (0, 0), (0, 0), 0, 0, 0, {}⟩, []⟩
  let resultsMany := [("a", a), ("b", b), ("c", unassigned)] ++ extra.map (fun k => (k, a))
  let selected := featured titlesMany resultsMany
  expect (selected.length == limit && selected.head!.key == "b" && (selected.all (·.key != "c"))) "chart limit"
  let md := overview titlesMany groups resultsMany false
  expect (md.contains s!"top {limit}" && md.contains "[C](docs/progress/c.md)") "complete README tables"
  let bExcl := {b.score with excluded := 1}
  let delta := changes [("a", bExcl), ("fresh", b.score)] [("a", a.score), ("gone", unassigned.score)]
  expect (delta.contains "| Document or scope | Stage | Pending sections | Excluded | Spec | Interop | Peers / bugs / contracts |" &&
    delta.contains "| 0 → 1 | 1/4 (25.0%) → 1/1 (100.0%) | 0/4 (0.0%) → 1/1 (100.0%) | 0 / 0 / 0 → 2 / 1 / 3 |" &&
    delta.contains "| fresh | Interop Tested | 0 | 0 |" &&
    delta.contains "| gone | Removed | — | — | — | — | — | — |") "CI summary changes"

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
