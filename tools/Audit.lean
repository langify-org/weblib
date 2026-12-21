import Weblib
import JsonTextLean
import JsonSchemaLean
import JsonRpcLean
import Greeting
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Audit the library from its sources. A module absent from the imports
above must not silently disappear from the check. -/
open Lean

private def modulesIn (root : System.FilePath) : IO (Array Name) := do
  let files ← root.walkDir
  (files.filter (·.extension == some "lean")).mapM (moduleNameOfFileName · (some root))

run_cmd do
  let env ← getEnv
  let specs := (← modulesIn "Spec").push `Weblib
  let impls ← modulesIn "Impl"
  let modules := specs ++ impls ++ #[`Greeting]
  let mut checked := 0
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throwError "missing audit import for {mod}"
    let data := env.header.moduleData[idx.toNat]!
    if specs.contains mod then
      for dep in data.imports do
        if impls.contains dep.module then throwError "{mod} imports implementation {dep.module}"
    for decl in data.constNames do
      for ax in ← collectAxioms decl do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{mod}: {decl} depends on {ax}"
      checked := checked + 1
  IO.println s!"Axiom audit: {checked} declarations in {modules.size} modules"
