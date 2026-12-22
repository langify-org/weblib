/-! Discover each subject by check.sh. Nix can supply its runner via WEBLIB_PEERS. Each comparison
owns its dependencies, observation, and report. -/
open System

private def run (cmd : String) (args : Array String) : IO UInt32 := do
  (← IO.Process.spawn {cmd, args}).wait

private def proofs (spec : Bool) : IO Unit := do
  -- Lake does not infer an executable root as an import of a standalone file.
  unless spec do
    unless (← run "lake" #["build", "+Greeting"]) == 0 do
      throw (IO.userError "failed to build the Greeting audit input")
  let audit := if spec then "tools/Audit.lean" else "tools/AuditAll.lean"
  unless (← run "lake" #["lean", audit]) == 0 do throw (IO.userError "audit failed")
  if spec then return
  let examples ← (FilePath.mk "examples").walkDir (fun p => pure (p.fileName != some "Mathlib"))
  for path in examples do
    if path.extension == some "lean" then
      unless (← run "lake" #["lean", path.toString]) == 0 do throw (IO.userError s!"failed: {path}")

def main (args : List String) : IO UInt32 := do
  if args.isEmpty || args == ["proofs"] || args == ["spec"] then
    proofs (args == ["spec"])
    if !args.isEmpty then return 0
  let entries ← (FilePath.mk "Interop").readDir
  let peers ← IO.getEnv "WEBLIB_PEERS"
  let mut rows := #[]
  let mut passed := 0
  let mut failed := 0
  let mut skipped := 0
  for entry in entries.qsort (·.fileName < ·.fileName) do
    let script := entry.path / "check.sh"
    unless args.isEmpty || args == ["interop"] || args == [entry.fileName] do continue
    unless ← script.pathExists do continue
    IO.eprintln s!"\n{entry.path}"
    let result ← match peers with
      | some dir => IO.Process.output {cmd := (FilePath.mk dir / entry.fileName).toString, args := #[script.toString]}
      | none => IO.Process.output {cmd := "bash", args := #["-euo", "pipefail", script.toString]}
    IO.eprint result.stderr
    let start := rows.size
    for line in result.stdout.splitOn "\n" do
      if result.exitCode == 0 && line.startsWith "|" && line.endsWith "|" then rows := rows.push line
      else if !line.isEmpty then IO.eprintln line
    match result.exitCode with
    | 0 =>
      passed := passed + 1
      if rows.size == start then rows := rows.push s!"| {entry.fileName} | passed | — |"
    | 77 =>
      skipped := skipped + 1
      rows := rows.push s!"| {entry.fileName} | skipped | — |"
    | code =>
      rows := rows.push s!"| {entry.fileName} | failed | exit {code} |"
      failed := failed + 1
  if passed + failed + skipped == 0 then
    IO.eprintln "No matching suite. Use lake test [-- spec | proofs | interop | <Interop directory>]."
    return 2
  IO.println "| Comparison | Result | Scope |"
  IO.println "| --- | --- | --- |"
  for row in rows do IO.println row
  IO.println s!"\nInterop suites: {passed} passed, {skipped} skipped, {failed} failed"
  return if failed == 0 then 0 else 1
