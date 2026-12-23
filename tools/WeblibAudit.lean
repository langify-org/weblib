import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Lean.DeclarationRange
import Lean.Meta.Basic
import Lean.Util.FoldConsts
import Lean.Util.Path

/-! Audit the declarations reachable from the public entry points.
Check imports from the compiled module headers, including modules with no declarations,
and extract kernel-checked `Iff` shapes for audited decision theorems. -/
open Lean

private def modulesIn (root : System.FilePath) : IO (Array Name) := do
  unless ← root.pathExists do return #[]
  let files ← root.walkDir
  (files.filter (·.extension == some "lean")).mapM (moduleNameOfFileName · (some root))

private def modulesUnder (srcDir sub : System.FilePath) : IO (Array Name) := do
  let target := srcDir / sub
  unless ← target.pathExists do return #[]
  let files ← target.walkDir
  (files.filter (·.extension == some "lean")).mapM (moduleNameOfFileName · (some srcDir))

private def optModule (file : System.FilePath) (mod : Name) : IO (Array Name) := do
  if ← file.pathExists then return #[mod] else return #[]

private structure ReviewedPackage where
  name : String
  spec : Array String
  decide : Array String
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
  | decide

private def Layer.grants (layer : Layer) (pkg : ReviewedPackage) : Array String :=
  match layer with
  | .spec => pkg.spec
  | .decide => pkg.decide

private structure Inventory where
  specs : Array Name
  decide : Array Name
  packages : Array ReviewedPackage

private inductive Origin where
  | spec
  | decide
  | builtin
  | external (pkg : ReviewedPackage)

private def Inventory.resolve (inv : Inventory) (name : Name) : Option Origin := do
  if inv.specs.contains name then return .spec
  if inv.decide.contains name then return .decide
  if [`Init, `Std, `Lean].contains name.getRoot then return .builtin
  let pkg ← inv.packages.find? fun p =>
    p.spec.contains name.toString || p.decide.contains name.toString
  return .external pkg

private def checkImports (env : Environment) (inv : Inventory)
    (layer : Layer) : Lean.Elab.Command.CommandElabM Unit := do
  let label := match layer with | .spec => "Spec" | .decide => "Decide"
  let builtinDir ← getLibDir (← getBuildDir)
  let modules := match layer with | .spec => inv.specs | .decide => inv.decide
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
      | .decide => unless layer matches .decide do throwError denied
      | .builtin => checkOrigin name builtinDir
      | .external pkg =>
        checkOrigin name (System.FilePath.mk ".lake/packages" / pkg.name / buildLib)
        unless (layer.grants pkg).contains name.toString do throwError denied
        used := used.push name.toString
  for pkg in inv.packages do
    for name in layer.grants pkg do
      unless used.contains name do
        throwError "unused {label} import permission for {pkg.name} module {name}"

private structure IffShape where
  lhs : Array String
  rhs : Array String
  premises : Array String
  unreferencedPremise : Bool
  deriving ToJson

private def inspectIff (ty : Expr) : MetaM (Option IffShape) :=
  Meta.forallTelescopeReducing ty fun xs body => do
    let concl ← if body.isAppOfArity ``Iff 2 then pure body else Meta.whnf body
    unless concl.isAppOfArity ``Iff 2 do return none
    let lhs := concl.getArg! 0
    let rhs := concl.getArg! 1
    let mut premises := #[]
    let mut unreferencedPremise := false
    for x in xs do
      let xTy ← Meta.inferType x
      if ← Meta.isProp xTy then
        let fid := x.fvarId!
        let reduced ← Meta.whnf xTy
        if reduced.isConstOf ``False || (!lhs.containsFVar fid && !rhs.containsFVar fid) then
          unreferencedPremise := true
        let rendered := (toString (← Meta.ppExpr xTy)).replace "\n" " "
        premises := premises.push rendered
    return some {
      lhs := lhs.getUsedConstants.map toString
      rhs := rhs.getUsedConstants.map toString
      premises
      unreferencedPremise
    }

def WeblibAudit.check (includeDecide : Bool) : Lean.Elab.Command.CommandElabM Unit := do
  let specs := (← modulesIn "Spec").push `Weblib
  let env ← getEnv
  let json ← IO.FS.readFile "policy/lean.json"
  let .ok packages := Json.parse json >>= fromJson? (α := Array ReviewedPackage)
    | throwError "invalid package reviews in policy/lean.json"
  let decideMods ← if includeDecide then modulesIn "Decide" else pure #[]
  let decideUmbrella ← if includeDecide then optModule "WeblibDecide.lean" `WeblibDecide else pure #[]
  let decide := decideMods ++ decideUmbrella
  let exampleMods ← if includeDecide then
      pure ((← modulesUnder "examples" "JsonRpcServer") ++
        (← optModule "examples/JsonRpcServer.lean" `JsonRpcServer) ++ #[`Greeting])
    else pure #[]
  let modules := specs ++ decide ++ exampleMods
  for mod in modules.push `WeblibAudit do
    checkOrigin mod buildLib
  let inv : Inventory := { specs, decide, packages }
  checkImports env inv .spec
  if includeDecide then checkImports env inv .decide
  -- Only the full audit can produce the evidence index. The progress tool
  -- consumes this file from a fresh temporary directory after a successful run.
  let output ← if includeDecide then IO.getEnv "WEBLIB_EVIDENCE" else pure none
  let mut evidence := #[]
  let mut checked := 0
  let nonEvidence := exampleMods ++ #[`Weblib, `WeblibDecide]
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throwError "missing audit import for {mod}"
    let data := env.header.moduleData[idx.toNat]!
    for decl in data.constNames do
      for ax in ← collectAxioms decl do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{mod}: {decl} depends on {ax}"
      checked := checked + 1
      if output.isSome && !nonEvidence.contains mod && !isPrivateName decl then
        let some info := env.find? decl | continue
        let some ranges ← findDeclarationRanges? decl | continue
        let root := if specs.contains mod then "Spec" else "Decide"
        let path := root ++ "/" ++ mod.toString.replace "." "/" ++ ".lean"
        let refs := if info.isTheorem then info.type.getUsedConstants.map toString else #[]
        let iffShape ← if info.isTheorem then
            Lean.Elab.Command.liftTermElabM (inspectIff info.type)
          else pure none
        let mut fields := [
          ("file", toJson path), ("line", toJson ranges.selectionRange.pos.line),
          ("module", toJson mod.getRoot.toString), ("theorem", toJson info.isTheorem),
          ("typeRefs", toJson refs)]
        if let some shape := iffShape then
          fields := fields ++ [("iff", toJson shape)]
        evidence := evidence.push (decl.toString, Json.mkObj fields)
  if let some path := output then
    IO.FS.writeFile path (Json.mkObj evidence.toList).compress
  IO.println s!"Axiom audit: {checked} declarations in {modules.size} modules"
