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

private def buildLib : System.FilePath := ".lake/build/lib/lean"

private def checkOrigin (name : Name) (dir : System.FilePath) :
    Lean.Elab.Command.CommandElabM Unit := do
  let expected := modToFilePath dir name "olean"
  let actual ← findOLean name
  let matchesDir ← if ← expected.pathExists then
      pure ((← IO.FS.realPath actual) == (← IO.FS.realPath expected))
    else pure false
  unless matchesDir do
    throwError "{name} resolves to {actual}, outside the reviewed location {dir}"

private inductive Layer where
  | spec
  | impl

private def Layer.grants (layer : Layer) (pkg : ReviewedPackage) : Array String :=
  match layer with
  | .spec => pkg.spec
  | .impl => pkg.impl

private structure Inventory where
  specs : Array Name
  impl : Array Name
  packages : Array ReviewedPackage

private inductive Origin where
  | spec
  | impl
  | builtin
  | external (pkg : ReviewedPackage)

private def Inventory.resolve (inv : Inventory) (name : Name) : Option Origin := do
  if inv.specs.contains name then return .spec
  if inv.impl.contains name then return .impl
  if [`Init, `Std, `Lean].contains name.getRoot then return .builtin
  let pkg ← inv.packages.find? fun p =>
    p.spec.contains name.toString || p.impl.contains name.toString
  return .external pkg

private def checkImports (env : Environment) (inv : Inventory)
    (layer : Layer) : Lean.Elab.Command.CommandElabM Unit := do
  let label := match layer with | .spec => "Spec" | .impl => "Impl"
  let builtinDir ← getLibDir (← getBuildDir)
  let modules := match layer with | .spec => inv.specs | .impl => inv.impl
  let mut used := #[]
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throwError "missing audit import for {mod}"
    for dep in env.header.moduleData[idx.toNat]!.imports do
      let name := dep.module
      let denied := m!"{label} module {mod} imports unapproved module {name}"
      let some origin := inv.resolve name | throwError denied
      -- Local origins were checked once per module, including entry points.
      match origin with
      | .spec => pure ()
      | .impl => unless layer matches .impl do throwError denied
      | .builtin => checkOrigin name builtinDir
      | .external pkg =>
        checkOrigin name (System.FilePath.mk ".lake/packages" / pkg.name / buildLib)
        unless (layer.grants pkg).contains name.toString do throwError denied
        used := used.push name.toString
  for pkg in inv.packages do
    for name in layer.grants pkg do
      unless used.contains name do
        throwError "unused {label} import permission for {pkg.name} module {name}"

def WeblibAudit.check (includeImpl : Bool) : Lean.Elab.Command.CommandElabM Unit := do
  let specs := (← modulesIn "Spec").push `Weblib
  let env ← getEnv
  let json ← IO.FS.readFile "policy/lean.json"
  let .ok packages := Json.parse json >>= fromJson? (α := Array ReviewedPackage)
    | throwError "invalid package reviews in policy/lean.json"
  let impl ← if includeImpl then modulesIn "Impl" else pure #[]
  let modules := specs ++ impl ++ (if includeImpl then #[`Greeting] else #[])
  for mod in modules.push `WeblibAudit do
    checkOrigin mod buildLib
  let inv : Inventory := { specs, impl, packages }
  checkImports env inv .spec
  if includeImpl then checkImports env inv .impl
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
          ("module", toJson mod.getRoot.toString), ("theorem", toJson info.isTheorem),
          ("typeRefs", toJson refs)])
  if let some path := output then
    IO.FS.writeFile path (Json.mkObj evidence.toList).compress
  IO.println s!"Axiom audit: {checked} declarations in {modules.size} modules"
