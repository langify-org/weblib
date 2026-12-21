import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Lean.DeclarationRange
import Lean.Util.FoldConsts

/-! Audit the declarations reachable from the public entry points.
Every source module must be present. Spec may depend only on itself and Lean. -/
open Lean

private def modulesIn (root : System.FilePath) : IO (Array Name) := do
  let files ← root.walkDir
  (files.filter (·.extension == some "lean")).mapM (moduleNameOfFileName · (some root))

def WeblibAudit.check (includeImpl : Bool) : Lean.Elab.Command.CommandElabM Unit := do
  let specs := (← modulesIn "Spec").push `Weblib
  let mut modules := specs
  if includeImpl then modules := modules ++ (← modulesIn "Impl") ++ #[`Greeting]
  let env ← getEnv
  -- Only the full audit can produce the evidence index. The progress tool
  -- consumes this file from a fresh temporary directory after a successful run.
  let output ← if includeImpl then IO.getEnv "WEBLIB_EVIDENCE" else pure none
  let mut evidence := #[]
  let mut checked := 0
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throwError "missing audit import for {mod}"
    let data := env.header.moduleData[idx.toNat]!
    if specs.contains mod then
      for dep in data.imports do
        unless specs.contains dep.module || [`Init, `Std, `Lean].contains dep.module.getRoot do
          throwError "{mod} imports {dep.module} outside Spec"
    for decl in data.constNames do
      for ax in ← collectAxioms decl do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{mod}: {decl} depends on {ax}"
      checked := checked + 1
      if output.isSome && mod != `Greeting && mod != `Weblib && !isPrivateName decl then
        let some info := env.find? decl | continue
        let some ranges ← findDeclarationRanges? decl | continue
        let root := if specs.contains mod then "Spec" else "Impl"
        let path := root ++ "/" ++ mod.toString.replace "." "/" ++ ".lean"
        let refs := if info.isTheorem then info.type.getUsedConstants.map toString else #[]
        evidence := evidence.push (decl.toString, Json.mkObj [
          ("file", toJson path), ("line", toJson ranges.selectionRange.pos.line),
          ("theorem", toJson info.isTheorem), ("typeRefs", toJson refs)])
  if let some path := output then
    IO.FS.writeFile path (Json.mkObj evidence.toList).compress
  IO.println s!"Axiom audit: {checked} declarations in {modules.size} modules"
