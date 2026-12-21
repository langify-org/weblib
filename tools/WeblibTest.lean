/-! The only interop convention is a check.sh per subject. Each comparison
owns its dependencies, observation, and report. -/
open System

private def run (cmd : String) (args : Array String) : IO UInt32 := do
  (← IO.Process.spawn {cmd, args}).wait

private def proofs : IO Unit := do
  let examples ← (FilePath.mk "examples").walkDir (fun p => pure (p.fileName != some "Mathlib"))
  for path in #[FilePath.mk "tools/Audit.lean"] ++ examples do
    if path.extension == some "lean" then
      unless (← run "lake" #["lean", path.toString]) == 0 do throw (IO.userError s!"failed: {path}")

def main (args : List String) : IO UInt32 := do
  if args.isEmpty || args == ["proofs"] then
    proofs
    if !args.isEmpty then return 0
  let entries ← (FilePath.mk "Interop").readDir
  let mut passed := 0
  let mut failed := 0
  let mut skipped := 0
  for entry in entries.qsort (·.fileName < ·.fileName) do
    let script := entry.path / "check.sh"
    unless args.isEmpty || args == ["interop"] || args == [entry.fileName] do continue
    unless ← script.pathExists do continue
    IO.println s!"\n{entry.path}"
    match ← run "bash" #["-euo", "pipefail", script.toString] with
    | 0 => passed := passed + 1
    | 77 => skipped := skipped + 1
    | code =>
      IO.eprintln s!"{entry.path} exited with {code}"
      failed := failed + 1
  if passed + failed + skipped == 0 then
    IO.eprintln "No matching suite. Use lake test [-- proofs | interop | <Interop directory>]."
    return 2
  IO.println s!"\nInterop suites: {passed} passed, {skipped} skipped, {failed} failed"
  return if failed == 0 then 0 else 1
