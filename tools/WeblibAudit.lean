import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Lean.DeclarationRange
import Lean.Util.FoldConsts
import Lean.Util.Path

/-! Audit the declarations reachable from the public entry points.
Check imports from the compiled module headers, including modules with no declarations. -/
open Lean

private def modulesIn (root : System.FilePath) : IO (Array Name) := do
  let files ← root.walkDir
  (files.filter (·.extension == some "lean")).mapM (moduleNameOfFileName · (some root))

private structure ReviewedPackage where
  name : String
  spec : Array String
  impl : Array String
  deriving FromJson

private def checkImports (env : Environment) (packages : Array ReviewedPackage)
    (layer : String) (modules localModules : Array Name) : Lean.Elab.Command.CommandElabM Unit := do
  let builtinDir ← getLibDir (← getBuildDir)
  let mut used := #[]
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throwError "missing audit import for {mod}"
    for dep in env.header.moduleData[idx.toNat]!.imports do
      let name := dep.module
      if localModules.contains name then continue
      let dir ← if [`Init, `Std, `Lean].contains name.getRoot then
          pure builtinDir
        else
          let some pkg := packages.find? (fun p =>
            (if layer == "Spec" then p.spec else p.impl).contains name.toString)
            | throwError "{layer} module {mod} imports unapproved module {name}"
          used := used.push name.toString
          pure (System.FilePath.mk ".lake" / "packages" / pkg.name / ".lake" / "build" / "lib" / "lean")
      -- A module name alone cannot identify the package that supplied it.
      let expected := modToFilePath dir name "olean"
      let matchesDir ← if ← expected.pathExists then
          pure ((← IO.FS.realPath (← findOLean name)) == (← IO.FS.realPath expected))
        else pure false
      unless matchesDir do
        throwError "{mod} imports {name} from outside the reviewed location {dir}"
  for pkg in packages do
    for name in (if layer == "Spec" then pkg.spec else pkg.impl) do
      unless used.contains name do
        throwError "unused {layer} import permission for {pkg.name} module {name}"

def WeblibAudit.check (includeImpl : Bool) : Lean.Elab.Command.CommandElabM Unit := do
  let specs := (← modulesIn "Spec").push `Weblib
  let env ← getEnv
  let json ← IO.FS.readFile "policy/lean.json"
  let .ok packages := Json.parse json >>= fromJson? (α := Array ReviewedPackage)
    | throwError "invalid package reviews in policy/lean.json"
  checkImports env packages "Spec" specs specs
  let mut modules := specs
  if includeImpl then
    let impl ← modulesIn "Impl"
    checkImports env packages "Impl" impl (specs ++ impl)
    modules := specs ++ impl ++ #[`Greeting]
  -- Only the full audit can produce the evidence index. The progress tool
  -- consumes this file from a fresh temporary directory after a successful run.
  let output ← if includeImpl then IO.getEnv "WEBLIB_EVIDENCE" else pure none
  let mut evidence := #[]
  let mut checked := 0
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throwError "missing audit import for {mod}"
    let data := env.header.moduleData[idx.toNat]!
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
