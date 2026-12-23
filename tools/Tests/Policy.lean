import Policy

/-! Exercise the dependency boundary, standalone script options and actual
compiled imports. The intentionally unsound fixtures live only in a temp dir. -/
open Lean System Policy

private def rejects (result : Except String α) (message := "") : IO Unit := do
  match result with
  | .error e => unless e.contains message do throw <| IO.userError s!"expected {message}, got {e}"
  | .ok _ => throw <| IO.userError s!"expected failure: {message}"

private def dependencies : IO Unit := do
  let rev := String.ofList (List.replicate 40 'a')
  let url := "https://github.com/example/parser"
  let req : Requirement := ⟨"parser", url, rev⟩
  let config : Config := {name := "weblib", direct := [req]}
  let pkg : Locked := ⟨"parser", "git", url, rev, some rev, "lakefile.toml", none, none, false⟩
  let lock : Manifest := ⟨"weblib", ".lake/packages", ".lake", [pkg]⟩
  let hash := "sha256-" ++ String.ofList (List.replicate 43 'A') ++ "="
  let r : Review := ⟨"parser", "example/parser", rev, hash, "MIT", "Parsing", ["Parser.Read"], []⟩
  let test := fun (deps : List Requirement) (pkgs : List Locked) (rs : List Review) =>
    validate {config with direct := deps} {lock with packages := pkgs} rs
  let toml := s!"name = \"weblib\"\n[[require]]\nname = \"parser\"\ngit = \"{url}\"\nrev = \"{rev}\""
  let cfg ← parseConfig toml
  IO.ofExcept (validate cfg lock [r])
  let escaped := {pkg with name := "«test-dep»"}
  let dep := {req with name := "test-dep"}
  let review := {r with name := "test-dep"}
  IO.ofExcept (test [dep] [escaped] [review])
  rejects (test [dep] [escaped, {pkg with name := "test-dep"}] [review]) "duplicate"
  for name in ["«test-dep", "test-dep»", "«../test-dep»", "««test-dep»»"] do
    rejects (test [dep] [{pkg with name}] [review]) "invalid"
  rejects (test [dep] [escaped] [{r with name := escaped.name}]) "invalid"
  let other := {pkg with name := "«other-dep»", inherited := true, url := "https://github.com/other/dep", inputRev := some "main"}
  let extra := {r with name := "other-dep", repo := "other/dep", spec := []}
  rejects (test [req] [pkg, other] [r]) "other-dep"
  IO.ofExcept (test [req] [pkg, other] [r, extra])
  rejects (test [req] [pkg, other] [r, {extra with decide := ["Dep"]}]) "direct dependency"
  for d in [{req with rev := "main"}, {req with git := other.url}] do
    rejects (test [d] [pkg] [r])
  for p in [{pkg with rev := String.ofList (List.replicate 40 'b')}, {pkg with url := url ++ "-copy"},
      {pkg with type := "path"}, {pkg with inherited := true}, {pkg with subDir := some "elsewhere"},
      {pkg with inputRev := some "main"}] do
    rejects (test [req] [p] [r])
  for bad in [{r with rev := "main"}, {r with hash := ""}, {r with license := " "},
      {r with spec := ["Parser.*"]}, {r with spec := ["Std.Fake"]}, {r with spec := ["Parser", "Parser"]}] do
    rejects (test [req] [pkg] [bad])
  rejects (validate config lock [r, r]) "duplicate"
  rejects (validate config lock []) "missing"
  rejects (Json.parse "[{\"spec\": [], \"spec\": [\"Other\"]}]") "duplicate"
  rejects (validate {config with packagesDir := "other"} lock [r]) "directories"
  rejects (test [req] [] [r]) "stale"
  rejects (test [req] [] []) "unlocked"
  IO.ofExcept (test [] [] [])
  IO.FS.withTempDir fun root => do
    -- The repository currently has no packages. Exercise the actual decoders
    -- with both omitted and explicit nullable fields from Lake's git lock.
    IO.FS.createDir (root / "policy")
    IO.FS.writeFile (root / "lakefile.toml") toml
    let manifest := r#"{"name":"weblib","packagesDir":".lake/packages","lakeDir":".lake","packages":[
      {"name":"parser","type":"git","url":"URL","rev":"REV","inputRev":"REV",
       "configFile":"lakefile.toml","subDir":null,"inherited":false}]}"#
    let review := r#"[{"name":"parser","repo":"example/parser","rev":"REV","hash":"HASH",
      "license":"MIT","reason":"Parsing","spec":["Parser.Read"],"decide":[]}]"#
    let review := (review.replace "REV" rev).replace "HASH" hash
    IO.FS.writeFile (root / "lake-manifest.json") ((manifest.replace "URL" url).replace "REV" rev)
    IO.FS.writeFile (root / "policy/lean.json") review
    let (out, _) ← IO.FS.withIsolatedStreams (Policy.check root)
    unless out.contains "1 (1 direct)" do throw <| IO.userError out
    for invalid in [review.replace "\"decide\":[]" "\"decide\":[],\"extra\":true",
        review.replace "\"decide\":[]" "\"other\":[]", review.replace "\"decide\":[]" "\"decide\":null"] do
      rejects ((Json.parse invalid).bind readReviews)
    let .error e ← (parseConfig (toml ++ "\npath = \"elsewhere\"")).toBaseIO
      | throw <| IO.userError "accepted an extra require field"
    unless e.toString.contains "only name, git and rev" do throw e
    IO.FS.createDir (root / ".lake")
    IO.FS.writeFile (root / ".lake/package-overrides.json") "{}"
    let .error e ← (Policy.check root).toBaseIO | throw <| IO.userError "accepted overrides"
    unless e.toString.contains "overrides" do throw e

private def runProbe (args : IO.Process.SpawnArgs) (expected := "") : IO Unit := do
  let r ← IO.Process.output args
  let output := r.stdout ++ r.stderr
  unless (r.exitCode == 0) == expected.isEmpty && output.contains expected do
    throw <| IO.userError s!"{args.cmd} {args.args}: expected '{expected}', got {r.exitCode}\n{output}"

private def scripts : IO Unit := IO.FS.withTempDir fun root => do
  let script := root / "Probe.lean"
  for (decl, err) in [("def value : Nat := 1", ""),
      ("def value (unused : Nat) := 1", "linter.unusedVariables"),
      ("public def value := 1", "linter.redundantVisibility")] do
    IO.FS.writeFile script (decl ++ "\ndef main : IO Unit := pure ()\n")
    runProbe {cmd := "bash", args := #["tools/run-lean.sh", script.toString]} err

private def imports : IO Unit := IO.FS.withTempDir fun root => do
  let build := root / ".lake/build/lib/lean"
  let peer := root / ".lake/packages/example/.lake/build/lib/lean"
  for dir in [root / "Spec", root / "Decide", root / "policy", build, peer] do IO.FS.createDirAll dir
  let lean := fun (args : Array String) (paths : List FilePath) (err : String) =>
    runProbe {cmd := "lean", args, cwd := root, env := #[("LEAN_PATH", some (System.SearchPath.toString paths))]} err
  let compile := fun (name code : String) (dir : FilePath) => do
    IO.FS.writeFile (root / (name ++ ".lean")) (code ++ "\n")
    lean #["-o", (dir / (name ++ ".olean")).toString, name ++ ".lean"] [build, peer] ""
  compile "WeblibAudit" (← IO.FS.readFile "tools/WeblibAudit.lean") build
  compile "Peer" "axiom assumptionFromPeer : False\ntheorem viaPeer : False := assumptionFromPeer" peer
  compile "Reference" "import Peer" build
  IO.FS.writeFile (root / "Decide/Reference.lean") ""
  compile "Greeting" "import Reference" build
  IO.FS.writeFile (root / "Audit.lean")
    "import Weblib\nimport Greeting\nimport WeblibAudit\nrun_cmd WeblibAudit.check true\n"
  let audit := fun (code err : String) (spec decide : List String) (pkg shadow : String) => do
    compile "Weblib" code build
    let review := Json.mkObj [("name", toJson pkg), ("spec", toJson spec), ("decide", toJson decide)]
    IO.FS.writeFile (root / "policy/lean.json") (toJson [review]).compress
    if shadow.isEmpty then lean #["Audit.lean"] [build, peer] err
    else IO.FS.withTempDir fun tmp => do
      let file := shadow ++ ".olean"
      IO.FS.writeBinFile (tmp / file) (← IO.FS.readBinFile (build / file))
      lean #["Audit.lean"] [tmp, build, peer] err
  audit "import Peer" "" ["Peer"] ["Peer"] "example" ""
  audit "import Peer" "Spec module Weblib imports unapproved module Peer" [] ["Peer"] "example" ""
  audit "import Reference" "unapproved module Reference" [] ["Peer"] "example" ""
  audit "import Peer" "Decide module Reference imports unapproved module Peer" ["Peer"] [] "example" ""
  audit "import Peer" "outside the reviewed location" ["Peer"] ["Peer"] "wrong" ""
  audit "def x := 1" "unused Spec import permission" ["Peer"] ["Peer"] "example" ""
  for name in ["Weblib", "Reference", "Greeting", "WeblibAudit"] do
    audit "def x := 1" s!"{name} resolves to" [] ["Peer"] "example" name
  audit "import Peer\ntheorem leak : False := viaPeer" "depends on assumptionFromPeer" ["Peer"] ["Peer"] "example" ""
  audit "theorem gap : False := by sorry" "depends on sorryAx" [] ["Peer"] "example" ""
  -- Verify kernel `Iff` shape extraction in WEBLIB_EVIDENCE (clean ↔, one-way →, and vacuous/unreferenced Prop).
  IO.FS.writeFile (root / "Spec/Sample.lean") ""
  compile "Sample" "def Valid (n : Nat) : Prop := n = 0" build
  compile "Reference" (String.intercalate "\n" [
    "import Sample",
    "def check (n : Nat) : Bool := n == 0",
    "theorem check_iff (n : Nat) : check n = true ↔ Valid n := by simp [check, Valid]",
    "theorem check_sound (n : Nat) : check n = true → Valid n := (check_iff n).mp",
    "theorem check_vacuous (n : Nat) (_h : False) : check n = true ↔ Valid n := check_iff n",
    "theorem check_guarded (n : Nat) (_h : n = 0) : check n = true ↔ Valid n := check_iff n"]) build
  compile "Weblib" "import Sample" build
  IO.FS.writeFile (root / "policy/lean.json") "[]"
  let evPath := root / "evidence.json"
  runProbe {
    cmd := "lean", args := #["Audit.lean"], cwd := root,
    env := #[("LEAN_PATH", some (System.SearchPath.toString [build, peer])),
             ("WEBLIB_EVIDENCE", some evPath.toString)]
  } ""
  let ev ← IO.ofExcept (Json.parse (← IO.FS.readFile evPath))
  let iffOf := fun (name : String) => (ev.getObjVal? name).bind (·.getObjVal? "iff")
  let okIff ← IO.ofExcept (iffOf "check_iff")
  unless (← IO.ofExcept (okIff.getObjValAs? Bool "unreferencedPremise")) == false do
    throw <| IO.userError "expected check_iff to have no unreferenced premise"
  if (iffOf "check_sound").isOk then
    throw <| IO.userError "expected one-way implication check_sound to have no iff shape"
  for bad in ["check_vacuous", "check_guarded"] do
    let badIff ← IO.ofExcept (iffOf bad)
    unless (← IO.ofExcept (badIff.getObjValAs? Bool "unreferencedPremise")) == true do
      throw <| IO.userError s!"expected {bad} to flag unreferencedPremise"

#eval do
  dependencies
  scripts
  imports
