import Lake.Load.Toml
import Lake.Toml.Load

/-! Check sources before building anything with Lake. Keep this file runnable
with plain Lean, even when the workspace configuration cannot be trusted. -/
open Lean System
namespace Policy

structure Requirement where
  name : String
  git : String
  rev : String

structure Config where
  name : String
  packagesDir : String := ".lake/packages"
  direct : List Requirement := []

structure Locked where
  name : String
  type : String
  url : String
  rev : String
  inputRev : Option String
  configFile : String
  manifestFile : Option String
  subDir : Option String
  inherited : Bool
  deriving FromJson

structure Manifest where
  name : String
  packagesDir : String
  lakeDir : String
  packages : List Locked
  deriving FromJson

structure Review where
  name : String
  repo : String
  rev : String
  hash : String
  license : String
  reason : String
  spec : List String
  decide : List String
  deriving FromJson

def ensure (ok : Bool) (message : String) : Except String Unit :=
  unless ok do throw message

def readReviews (data : Json) : Except String (List Review) := do
  (← data.getArr?).toList.mapM fun row => do
    ensure ((← row.getObj?).size == 8) "check review fields"
    fromJson? row

private def field (t : Lake.Toml.Table) (key : Name) : Except String String :=
  match t.find? key with
  | some (.string _ s) => pure s
  | _ => throw s!"lakefile.toml: expected string for {key}"

def decode (t : Lake.Toml.Table) : Except String Config := do
  let name ← field t `name
  let packagesDir ← if (t.find? `packagesDir).isSome then field t `packagesDir else pure ".lake/packages"
  let some req := t.find? `require | return {name, packagesDir}
  let .array _ rows := req | throw "expected a package list"
  let direct ← rows.toList.mapM fun row => do
    let .table _ dep := row | throw "expected a dependency table"
    ensure (dep.items.size == 3) "expected only name, git and rev in require"
    return {name := ← field dep `name, git := ← field dep `git, rev := ← field dep `rev : Requirement}
  return {name, packagesDir, direct}

def parseConfig (input : String) : IO Config := do
  let ctx := Parser.mkInputContext input "lakefile.toml"
  match ← (Lake.Toml.loadToml ctx).toBaseIO with
  | .ok table => IO.ofExcept (decode table)
  | .error log => throw <| IO.userError (String.join (← log.toList.mapM (·.toString)))

private def validPackage (s : String) : Bool :=
  !s.isEmpty && !s.startsWith "-" && s.all fun (c : Char) => c.isAlphanum || c == '_' || c == '-'

private def validModule (s : String) : Bool :=
  let parts := s.splitOn "."
  !["Init", "Std", "Lean"].contains (parts.headD "") && parts.all fun p =>
    !p.isEmpty && !p.front.isDigit && p.all fun (c : Char) => c.isAlphanum || c == '_' || c == '\''

private def validRepo (s : String) : Bool :=
  match s.splitOn "/" with
  | [owner, repo] =>
    !owner.isEmpty && owner.all (fun (c : Char) => c.isAlphanum || c == '-') &&
    !repo.isEmpty && !repo.startsWith "." && repo.all (fun (c : Char) => c.isAlphanum || "_.-".contains c)
  | _ => false

-- Lake serializes escaped names but uses their unescaped spelling on disk.
private def rawName (s : String) : String :=
  if s.startsWith "«" && s.endsWith "»" then ((s.drop 1).dropEnd 1).copy else s

private def packages (source : String) (nameOf : α → String) (rows : List α) :
    Except String (Std.TreeMap String α) := do
  let mut result := ∅
  for row in rows do
    let name := nameOf row
    ensure (validPackage name && !result.contains name) s!"{source}: invalid or duplicate package {name}"
    result := result.insert name row
  return result

def validate (config : Config) (manifest : Manifest) (reviews : List Review) : Except String Unit := do
  let direct ← packages "lakefile.toml" (·.name) config.direct
  let locked ← packages "lake-manifest.json" (rawName ·.name) manifest.packages
  let approved ← packages "policy/lean.json" (·.name) reviews
  ensure (config.name == "weblib" && manifest.name == "weblib") "wrong root package"
  ensure (config.packagesDir == ".lake/packages" && manifest.packagesDir == config.packagesDir &&
    manifest.lakeDir == ".lake") "expected standard Lake directories"
  for name in approved.keys do
    ensure (locked.contains name) s!"stale review for {name}"
  for name in direct.keys do
    ensure (locked.contains name) s!"unlocked requirement {name}"
  ensure (locked.isEmpty || !direct.isEmpty) "lock contains packages without a root dependency"
  let mut owners : Std.TreeMap String String := ∅
  for (name, lock) in locked do
    let some r := approved[name]? | throw s!"missing review for {name}"
    ensure (!r.license.trimAscii.isEmpty && !r.reason.trimAscii.isEmpty) s!"{name}: record license and rationale"
    ensure (validRepo r.repo) s!"{name}: expected GitHub owner/repository"
    let url := "https://github.com/" ++ r.repo
    ensure (lock.type == "git" && (lock.url == url || lock.url == url ++ ".git")) s!"{name}: unreviewed source"
    ensure (lock.subDir.isNone && ["lakefile.toml", "lakefile.lean"].contains lock.configFile &&
      lock.manifestFile.all (· == "lake-manifest.json")) s!"{name}: expected package at repository root"
    ensure (r.rev.length == 40 && r.rev.all (fun (c : Char) => c.isDigit || "abcdef".contains c) && r.rev == lock.rev)
      s!"{name}: pin and review the resolved commit"
    ensure (r.hash.length == 51 && r.hash.startsWith "sha256-" && r.hash.endsWith "=" &&
      ((r.hash.drop 7).dropEnd 1).all (fun (c : Char) => c.isAlphanum || "+/".contains c))
      s!"{name}: expected unpacked Nix SHA-256"
    ensure (lock.inherited == !direct.contains name) s!"{name}: direct dependency mismatch"
    if let some dep := direct[name]? then
      ensure (dep.git == lock.url && dep.rev == lock.rev && lock.inputRev == some lock.rev)
        s!"{name}: use explicit git and the reviewed full commit in lakefile.toml"
    for imports in [r.spec, r.decide] do
      ensure (imports.eraseDups == imports) s!"{name}: expected distinct imports"
      ensure (imports.isEmpty || direct.contains name) s!"{name}: declare a direct dependency before importing"
      for mod in imports do
        ensure (validModule mod) s!"{name}: invalid external module {mod}"
        ensure (owners.getD mod name == name) s!"{mod}: conflicting package owners"
        owners := owners.insert mod name

def check (root : FilePath) : IO Unit := do
  if ← (root / "lakefile.lean").pathExists then throw <| IO.userError "review alternate Lake configuration"
  if ← (root / ".lake/package-overrides.json").pathExists then
    throw <| IO.userError "local Lake overrides replace reviewed sources, check in a clean checkout"
  let config ← parseConfig (← IO.FS.readFile (root / "lakefile.toml"))
  let read := fun path => do IO.ofExcept (Json.parse (← IO.FS.readFile (root / path)))
  let reviews ← IO.ofExcept (readReviews (← read "policy/lean.json"))
  let manifest ← IO.ofExcept (fromJson? (← read "lake-manifest.json"))
  IO.ofExcept (validate config manifest reviews)
  IO.println s!"Reviewed Lake packages: {reviews.length} ({config.direct.length} direct)"

end Policy

def main : IO Unit := Policy.check "."
