import Progress.Publish
import Progress.Refresh

/-! Measure the checked-out Weblib tree. Check and write never fetch standards. -/
open Progress System

private def usage := "Usage: lake exe progress COMMAND
  lint                                  check local inventories
  verify                                verify pinned editions, headings and excerpts online
  find TARGET                           look up a declaration, test, document or document/requirement
  dependents DOCUMENT                   list direct and indirect inventory consumers
  check [--nix-evidence DIR]            check proofs, comparisons and generated reports
  write                                 collect evidence and regenerate reports
  summary [--before FILE]               print the CI Markdown summary
  scaffold NAME EDITION URL FORMAT      print a pinned outline (numbered, headings or draft)
  refresh                               fetch indexes and replace standards/catalog.json"

private def run (args : List String) : IO Unit := do
  match args with
  | ["-h"] | ["--help"] => IO.println usage
  | ["refresh"] => refresh
  | ["scaffold", name, edition, url, format] => IO.println (← scaffold name edition url format)
  | ["find", target] =>
    let (_, docs, _) ← load
    (← IO.ofExcept (find docs target)).forM IO.println
  | ["dependents", key] =>
    let (_, docs, _) ← load
    for path in ← IO.ofExcept (dependentPaths docs key) do
      IO.println s!"{" → ".intercalate path}  {reportDir}/{path.getLast!}.md"
  | ["summary"] => summary none
  | ["summary", "--before", path] => summary (some path)
  | ["lint"] | ["verify"] =>
    let (catalog, docs, peers) ← load
    let count := (docs.map fun (_, doc) => (activeRequirements doc.sections).length).sum
    IO.println s!"{catalog.targets.length} targets, {docs.length} inventories, {count} requirements, {peers.length} peers"
    if args == ["verify"] then
      for (key, doc) in docs do verify key doc
  | ["check", "--nix-evidence", dir] => publish (← build dir) false
  | ["check"] | ["write"] =>
    IO.FS.withTempDir fun temp => do
      let dir ← IO.FS.realPath temp
      collect dir
      publish (← build dir) (args == ["write"])
  | _ => throw <| IO.userError usage

def main (args : List String) : IO UInt32 := do
  try
    run args
    return 0
  catch e =>
    IO.eprintln e
    return 1
