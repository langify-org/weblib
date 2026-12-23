import JsonTextDecide

/-! Optional external comparison against nst/JSONTestSuite's test_parsing directory.
Only y_ and n_ have a required outcome. Keep i_ results separate. -/
def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected a test_parsing directory")
  let mut passed := 0
  let mut accepted := 0
  let mut rejected := 0
  for file in ← (System.FilePath.mk dir).readDir do
    let name := file.fileName
    unless name.endsWith ".json" do continue
    let ok := (JsonText.parseBytes (← IO.FS.readBinFile file.path)).isSome
    if name.startsWith "i_" then
      if ok then accepted := accepted + 1 else rejected := rejected + 1
    else
      unless name.startsWith (if ok then "y_" else "n_") do
        throw (IO.userError s!"unexpected result for {name}, accepted = {ok}")
      passed := passed + 1
  if passed == 0 then throw (IO.userError "no y_/n_ fixtures")
  IO.println s!"| JSONTestSuite | {passed} required cases matched | discretionary · {accepted} accepted, {rejected} rejected |"
