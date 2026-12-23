import Progress.Report

/-! Check and write share a single renderer. Only check can consume pre-built
Nix evidence. Local writes always rerun proofs and all comparisons. -/
open Lean System
namespace Progress

def collect (dir : FilePath) : IO Unit := do
  let env := #[("WEBLIB_EVIDENCE", some (dir / "lean.json").toString),
    ("WEBLIB_OBSERVATIONS", some (dir / "observations.jsonl").toString), ("WEBLIB_SEED", some "20261221")]
  for mode in ["proofs", "interop"] do
    let result ← IO.Process.output {cmd := "lake", args := #["test", "--", mode], env}
    IO.eprint result.stderr
    IO.eprint result.stdout
    ensure (result.exitCode == 0) s!"lake test -- {mode} failed"
    if mode == "interop" then IO.FS.writeFile (dir / "suites.md") result.stdout

def suiteReport (raw : String) (expected : Nat) : Check String := do
  let header := "| Comparison | Result | Scope |"
  let [_, body] := raw.splitOn header | throw "expected one suite report"
  check (expected > 0 && body.trimAscii.endsWith s!"Interop suites: {expected} passed, 0 skipped, 0 failed")
    "incomplete comparison run, use nix develop .#interop"
  return header ++ body

def updateReadme (path body content : String) : Check String := do
  let err := s!"{path}: expected a single pair of progress markers"
  let [before, rest] := body.splitOn startMarker | throw err
  let [_, after] := rest.splitOn endMarker | throw err
  check (!before.contains endMarker) err
  return before ++ startMarker ++ "\n" ++ content ++ "\n" ++ endMarker ++ after

abbrev Files := Rows String

def build (dir : FilePath) : IO Files := do
  let (catalog, docs, peers) ← load
  let symbols ← readSymbols (dir / "lean.json")
  let suites ← IO.ofExcept <| suiteReport (← IO.FS.readFile (dir / "suites.md")) (← suiteNames).length
  let observations ← IO.FS.readFile (dir / "observations.jsonl")
  let runs ← IO.ofExcept <| observations.lines.toList.mapM fun line => (Ordered.parse line.copy).bind Run.decode
  let hits ← IO.ofExcept (hitsByTest peers runs true)
  let mut results := []
  let mut files := []
  for (key, doc) in docs do
    let result ← IO.ofExcept (measure key doc symbols hits docs)
    let some target := catalog.targets.lookup key | throw <| IO.userError s!"missing target {key}"
    results := (key, result) :: results
    files := (s!"{reportDir}/{key}.md", detail key target.url doc result symbols hits) :: files
  files := [(s!"{reportDir}/targets.md", targetList catalog results),
    (s!"{reportDir}/comparisons.md", comparisons suites runs),
    (s!"{reportDir}/summary.json", summaryJson results)] ++ files.reverse
  let titles := docs.map fun (key, doc) => (key, doc.name)
  for ja in [false, true] do
    let lang := if ja then ".ja" else ""
    for compact in [false, true] do
      let size := if compact then ".compact" else ""
      let path := s!"{reportDir}/dashboard{lang}{size}.svg"
      files := (path, chart titles catalog.groups results ja compact) :: files
    let path := s!"README{lang}.md"
    let content := overview titles catalog.groups results ja docs peers.length
    files := (path, ← IO.ofExcept (updateReadme path (← IO.FS.readFile path) content)) :: files
  return files

def publish (files : Files) (write : Bool) (root : FilePath := ".") : IO Unit := do
  let dir := root / reportDir
  if ← dir.isDir then
    for old in ← dir.readDir do
      if ["md", "svg", "json"].contains (old.path.extension.getD "") then
        ensure (files.lookup (reportDir ++ "/" ++ old.fileName)).isSome s!"untracked report {old.path}, check for a removed inventory"
  if write then IO.FS.createDirAll dir
  let mut changed := #[]
  for (file, content) in files do
    let path := root / file
    if ← path.pathExists then
      if (← IO.FS.readFile path) == content then continue
    changed := changed.push file
    if write then IO.FS.writeFile path content
  if !changed.isEmpty then
    IO.println ("Changed: " ++ ", ".intercalate changed.toList)
    ensure write "stale reports, run nix develop .#interop -c lake exe progress write"
  IO.println s!"Checked {files.length} files"

def find (docs : Documents) (target : String) : Check (List String) := do
  let mut lines := #[]
  for (key, doc) in docs do
    let decRefs := doc.decisions.flatMap (·.2.refs)
    if target == key || decRefs.contains target then
      for (name, dec) in doc.decisions do
        if target == key || dec.refs.contains target then
          lines := lines.push s!"{key}/decision:{name}  {dec.fn} ↔ {dec.contract} ({dec.iff})  {reportDir}/{key}.md#verified-decision-procedures"
    for (id, sec) in doc.sections do
      let .rules rules := sec | continue
      for (name, r) in rules do
        if ([key, key ++ "/" ++ name] ++ r.spec ++ r.pbt).contains target then
          lines := lines.push s!"{key}/{name}  {id}  {r.text}  {reportDir}/{key}.md#req-{name}"
  check (!lines.isEmpty) s!"no tracked requirement or decision for {target}"
  return lines.toList

private def readScores (path : FilePath) : IO (Rows Score) := do
  let data ← Ordered.read path
  IO.ofExcept do
    let mut rows := []
    for (key, value) in ← data.fields do
      rows := (key, ← value.decode) :: rows
      for (name, scope) in ← value.table "scopes" Ordered.decode false do
        rows := (key ++ " ↳ " ++ cell name, scope) :: rows
    return rows

def changes (current old : Rows Score) : String := Id.run do
  let mut lines := #["## Weblib coverage", "",
    "Indented scopes are included in their document. Pending sections keep fractions unknown.", "",
    "| Document or scope | Stage | Pending sections | Excluded | Spec | Interop | Peers / bugs / contracts | Implementation only / model only / both |",
    "| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |"]
  for key in ((current ++ old).map Prod.fst).eraseDups.mergeSort do
    let some now := current.lookup key
      | lines := lines.push s!"| {key} | Removed | — | — | — | — | — | — |"
        continue
    let prevRow := old.lookup key
    let fmtDelta := fun (a b : String) => if a == b then b else a ++ " → " ++ b
    let excluded := match prevRow with
      | some prev => fmtDelta (formatCount prev.excluded) (formatCount now.excluded)
      | none => formatCount now.excluded
    let peerStats := fun (s : Score) => s!"{s.peers} / {s.bugs} / {s.contracts}"
    let peersCol := match prevRow with
      | some prev => fmtDelta (peerStats prev) (peerStats now)
      | none => peerStats now
    let values := metrics now
    let previous := (prevRow.map metrics).getD values
    let delta := previous.zipWith fmtDelta values
    lines := lines.push (row ([key, now.status, formatCount now.pending, excluded] ++ delta ++ [peersCol, peerCounts now]))
  return "\n".intercalate lines.toList

def summary (before : Option FilePath) : IO Unit := do
  let current ← readScores (FilePath.mk reportDir / "summary.json")
  let old ← match before with | some path => readScores path | none => pure []
  IO.println (changes current old)
  if before.isNone then IO.println "\nFirst report. No comparison baseline."
  let mut report ← IO.FS.readFile (FilePath.mk reportDir / "comparisons.md")
  if let (some sha, some repo) := (← IO.getEnv "GITHUB_SHA", ← IO.getEnv "GITHUB_REPOSITORY") then
    let server := (← IO.getEnv "GITHUB_SERVER_URL").getD "https://github.com"
    report := report.replace "](../../" s!"]({server}/{repo}/tree/{sha}/"
  IO.println ("\n" ++ report)

end Progress
