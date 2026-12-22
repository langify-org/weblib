import Progress.Inventory

/-! Validate the proof auditor's public declarations and the suites' measured
observations before assigning credit to a document or any of its scopes. -/
open Lean System
namespace Progress

structure Symbol where
  file : String
  line : Nat
  «theorem» : Bool
  typeRefs : List String
  deriving FromJson

abbrev Symbols := Std.TreeMap String Symbol

def readSymbols (path : FilePath) : IO Symbols := do
  let data ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let fields ← IO.ofExcept data.getObj?
  let mut symbols := ∅
  for (k, v) in fields do
    symbols := symbols.insert k (← IO.ofExcept (fromJson? v))
  return symbols

def checkEvidence (key : String) (doc : Document) (symbols : Symbols) : Check Unit := do
  let resolve := fun (name kind : String) => do
    let some decl := symbols[name]? | throw s!"{key}: missing Lean {kind} {name}"
    check (kind == "declaration" || decl.theorem == (kind == "theorem")) s!"{key}: missing Lean {kind} {name}"
    if kind == "contract" then check (decl.file.startsWith "Spec/") s!"{key}: contract outside Spec: {name}"
    return decl
  let rules := requirements doc.sections
  for (name, rule) in rules do
    unless rule.spec.isEmpty do
      let decls ← rule.spec.mapM (resolve · "declaration")
      check (decls.all (·.file.startsWith "Spec/") && decls.any (!·.theorem))
        s!"{key}/{name}: include a definition and use only Spec evidence"
  for (name, op) in doc.operations do
    match op.evidence with
    | .missing => pure ()
    | .candidate fn => discard <| resolve fn "function"
    | .proved fn contract proof =>
      let thm ← resolve proof "theorem"
      discard <| resolve contract "contract"
      check (op.requirements.any fun id => (rules.lookup id).any (·.spec.contains contract))
        s!"{key}/{name}: contract {contract} is not linked to a listed requirement"
      -- These built-ins are named directly in the audited theorem type.
      unless ["String.toUTF8", "String.fromUTF8?", "ByteArray.validateUTF8"].contains fn do
        discard <| resolve fn "function"
      check (fn != contract && thm.typeRefs.contains fn && thm.typeRefs.contains contract)
        s!"{key}/{name}: theorem type must mention both {fn} and {contract}"

structure Peer where
  implementation : Option String
  model : Option String
  hits : Rows Nat

structure Run where
  suite : String
  node : String
  samples : Nat
  peers : List Peer

def Run.decode (data : Ordered) : Check Run := do
  let .arr peers ← data.get "peers" | throw "expected a list of peers"
  let peers ← peers.mapM fun v => do
    v.schema ["hits"] ["implementation", "model"]
    return {implementation := ← v.optional "implementation" none, model := ← v.optional "model" none,
            hits := ← v.table "hits" Ordered.decode : Peer}
  return {suite := ← data.readAs "suite", node := ← data.readAs "node", samples := ← data.readAs "samples", peers}

structure Observation where
  count : Nat
  implementation : Bool
  model : Bool

abbrev Hits := Std.TreeMap String Observation

def hitsByTest (runs : List Run) : Check Hits := do
  let mut hits : Hits := ∅
  let mut seen : Std.HashSet String := ∅
  for run in runs do
    let suite := run.suite
    check (validSuite suite && !seen.contains suite && label run.node && run.samples > 0 && !run.peers.isEmpty)
      s!"invalid or duplicate run for {suite}"
    seen := seen.insert suite
    for peer in run.peers do
      let impl := peer.implementation.isSome
      let model := peer.model.isSome
      check ((impl || model) && peer.implementation.all label && peer.model.all label)
        s!"{suite}: name the implementation or independent model for each observation"
      check (!peer.hits.isEmpty) s!"{suite}: missing observations"
      for (name, count) in peer.hits do
        let test := suite ++ "." ++ name
        check (identifier name && !hits.contains test) s!"{test}: invalid or duplicate observation"
        check (count ≤ run.samples) s!"{test}: invalid sample count"
        hits := hits.insert test ⟨count, impl, model⟩
  return hits

structure Counts where
  implementation : Nat := 0
  model : Nat := 0
  combined : Nat := 0
  deriving FromJson, ToJson, BEq, Inhabited

def Counts.total (c : Counts) := c.implementation + c.model + c.combined

def stages := ["Not Started", "In Progress", "Formalized", "Interop Tested"]

abbrev Fraction := Nat × Nat

structure Score where
  status : String
  pending : Nat
  «partial» : Nat
  spec : Fraction
  impl : Fraction
  interop : Fraction
  byPeer : Counts
  deriving FromJson, ToJson, Inhabited, BEq

structure Result where
  score : Score
  scopes : Rows Score := []
  deriving Inhabited, BEq

abbrev Results := Rows Result

def Result.json (r : Result) : Json :=
  let base := toJson r.score
  if r.scopes.isEmpty then base
  else base.setObjVal! "scopes" <| Json.mkObj (r.scopes.map fun (name, score) => (name, toJson score))

def score (key : String) (sections : Rows Section) (operations : Rows Operation)
    (hits : Hits) (remaining := 0) : Check Score := do
  let rules := requirements sections
  let pending := remaining + sections.countP (fun p => p.2 matches .classified "pending" _)
  -- A cross-section operation counts once in each scope that uses it.
  let ops := operations.filter fun (_, op) => op.requirements.any fun id => (rules.lookup id).isSome
  let proved := ops.countP (fun p => p.2.evidence matches .proved ..)
  let modeled := rules.countP (fun p => !p.2.spec.isEmpty && p.2.gap.isNone)
  let gaps := rules.countP (·.2.gap.isSome)
  let comparable := rules.countP (·.2.internal.isNone)
  let mut counts : Counts := {}
  for (name, rule) in rules do
    if rule.pbt.isEmpty then continue
    let observations ← rule.pbt.mapM fun test => do
      let some hit := hits[test]? | throw s!"{key}/{name}: observations missing: {test}"
      return hit
    if observations.all (·.count > 0) then
      let impl := observations.any (·.implementation)
      let model := observations.any (·.model)
      if impl && model then counts := {counts with combined := counts.combined + 1}
      else if impl then counts := {counts with implementation := counts.implementation + 1}
      else counts := {counts with model := counts.model + 1}
  let covered := counts.total
  let status :=
    if pending == 0 && modeled == rules.length && modeled > 0 then
      if proved == ops.length && proved > 0 && covered == comparable && covered > 0 then "Interop Tested"
      else "Formalized"
    else if modeled + gaps + proved + covered > 0 then "In Progress"
    else "Not Started"
  return ⟨status, pending, gaps, (modeled, rules.length), (proved, ops.length), (covered, comparable), counts⟩

def measure (key : String) (doc : Document) (symbols : Symbols) (hits : Hits) : Check Result := do
  checkEvidence key doc symbols
  let whole ← score key doc.sections doc.operations hits doc.pendingSections.length
  let scopes ← doc.scopes.mapM fun (name, ids) => do
    let selected := doc.sections.filter (ids.contains ·.1)
    return (name, ← score key selected doc.operations hits)
  return ⟨whole, scopes⟩

-- Keep the historical ASCII-only representation of the CI baseline.
private def asciiJson (s : String) : String :=
  let unit := fun n => "\\u" ++ String.ofList ((Nat.toDigits 16 n).leftpad 4 '0')
  s.foldl (init := "") fun out c =>
    let n := c.toNat
    if n < 127 then out.push c
    else if n < 65536 then out ++ unit n
    else out ++ unit (0xd800 + (n - 65536) / 1024) ++ unit (0xdc00 + n % 1024)

def summaryJson (results : Results) : String :=
  asciiJson (pretty (Json.mkObj (results.map fun (key, r) => (key, r.json)))) ++ "\n"

end Progress
