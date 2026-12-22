import Progress.Inventory

/-! Validate the proof auditor's public declarations and the suites' measured
observations before assigning credit to a document or any of its scopes. -/
open Lean System
namespace Progress

structure Symbol where
  file : String
  line : Nat
  module : String := ""
  «theorem» : Bool
  boolOnly : Bool := false
  typeRefs : List String
  specDefs : List String := []
  deriving FromJson

abbrev Symbols := Std.TreeMap String Symbol

def readSymbols (path : FilePath) : IO Symbols := do
  let data ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let fields ← IO.ofExcept data.getObj?
  let mut symbols := ∅
  for (k, v) in fields do
    symbols := symbols.insert k (← IO.ofExcept (fromJson? v))
  return symbols

private def specGraph (symbols : Symbols) : Std.HashMap String (List String) := Id.run do
  let isSpecDef := fun name => match symbols[name]? with
    | some s => s.file.startsWith "Spec/" && !s.theorem
    | none => false
  let addEdge := fun (m : Std.HashMap String (List String)) a b =>
    let m := m.insert a (b :: m.getD a [])
    m.insert b (a :: m.getD b [])
  let mut adj : Std.HashMap String (List String) := ∅
  for (name, sym) in symbols do
    if sym.file.startsWith "Spec/" && !sym.theorem then
      for dep in sym.specDefs do
        if dep != name && isSpecDef dep then
          adj := addEdge adj name dep
  return adj

private def reachableDefs (adj : Std.HashMap String (List String)) (seeds : List String) :
    Std.HashSet String := Id.run do
  let mut seen : Std.HashSet String := ∅
  let mut queue : Array String := #[]
  for s in seeds do
    unless seen.contains s do
      seen := seen.insert s
      queue := queue.push s
  let mut i := 0
  while i < queue.size do
    for next in adj.getD queue[i]! [] do
      unless seen.contains next do
        seen := seen.insert next
        queue := queue.push next
    i := i + 1
  return seen

private def inheritedRoots (key : String) (doc : Document) (allDocs : Documents) : List String := Id.run do
  let table := (key, doc) :: allDocs.filter (·.1 != key)
  let mut seen : Std.HashSet String := {key}
  let mut queue : Array String := #[key]
  let mut roots : List String := []
  let mut i := 0
  while i < queue.size do
    if let some d := table.lookup queue[i]! then
      roots := roots ++ d.roots
      for dep in d.uses do
        unless seen.contains dep do
          seen := seen.insert dep
          queue := queue.push dep
    i := i + 1
  return roots.eraseDups

def checkEvidence (key : String) (doc : Document) (symbols : Symbols) (allDocs : Documents := []) :
    Check Unit := do
  let resolve := fun (name kind : String) => do
    let some decl := symbols[name]? | throw s!"{key}: missing Lean {kind} {name}"
    check (kind == "declaration" || decl.theorem == (kind == "theorem")) s!"{key}: missing Lean {kind} {name}"
    if kind == "contract" || kind == "root" then
      check (decl.file.startsWith "Spec/") s!"{key}: {kind} outside Spec: {name}"
    return decl
  for root in doc.roots do
    let decl ← resolve root "root"
    check (!decl.boolOnly) s!"{key}: boolean-flag predicate cannot be a protocol root: {root}"
    check (decl.module.isEmpty || doc.modules.contains decl.module)
      s!"{key}: root {root} belongs outside declared modules"
  let utf8Builtins := ["String.toUTF8", "String.fromUTF8?", "ByteArray.validateUTF8"]
  let adj := specGraph symbols
  let connected := reachableDefs adj (inheritedRoots key doc allDocs)
  let rules := activeRequirements doc.sections
  let mut citedDefs : Std.HashSet String := ∅
  for (name, rule) in rules do
    unless rule.spec.isEmpty do
      check (!doc.roots.isEmpty) s!"{key}: declare roots for Spec evidence"
      let mut hasDef := false
      for dName in rule.spec do
        let decl ← resolve dName "declaration"
        check (decl.file.startsWith "Spec/") s!"{key}/{name}: include a definition and use only Spec evidence"
        check (!decl.boolOnly) s!"{key}/{name}: {dName} is an unanchored boolean-flag predicate"
        if decl.theorem then
          check (decl.typeRefs.any fun r => connected.contains r || utf8Builtins.contains r)
            s!"{key}/{name}: theorem {dName} does not reference any declaration connected to protocol roots"
        else
          hasDef := true
          citedDefs := citedDefs.insert dName
          check (connected.contains dName)
            s!"{key}/{name}: {dName} is disconnected from declared protocol roots"
      check hasDef s!"{key}/{name}: include a definition and use only Spec evidence"
  for root in doc.roots do
    check ((reachableDefs adj [root]).toList.any citedDefs.contains)
      s!"{key}: unused protocol root {root}"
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
      unless utf8Builtins.contains fn do
        discard <| resolve fn "function"
      check (fn != contract && thm.typeRefs.contains fn && thm.typeRefs.contains contract)
        s!"{key}/{name}: theorem type must mention both {fn} and {contract}"
  for div in doc.divergences do
    let thm ← resolve div.proof "theorem"
    check (thm.file.startsWith "Spec/" && thm.typeRefs.any connected.contains)
      s!"{key}: divergence theorem {div.proof} must be a Spec theorem connected to protocol roots"

structure Peer where
  peers : List String := []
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
    v.schema ["hits"] ["peers", "implementation", "model"]
    let peerIds : List String ← v.optional "peers" []
    check (((← v.fields).lookup "peers").all (fun _ => !peerIds.isEmpty && names peerIds))
      "empty or duplicate peer IDs"
    return {peers := peerIds, implementation := ← v.optional "implementation" none,
            model := ← v.optional "model" none, hits := ← v.table "hits" Ordered.decode : Peer}
  return {suite := ← data.readAs "suite", node := ← data.readAs "node", samples := ← data.readAs "samples", peers}

structure Observation where
  count : Nat
  implementation : Bool
  model : Bool

abbrev Hits := Std.TreeMap String Observation

def hitsByTest (approved : ReviewedPeers) (runs : List Run) (requireAllGrants := false) : Check Hits := do
  let mut hits : Hits := ∅
  let mut seen : Std.HashSet String := ∅
  let mut usedGrants : Std.HashSet (String × String) := ∅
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
      if impl then
        check (!peer.peers.isEmpty && names peer.peers)
          s!"{suite}: list reviewed peer IDs from policy/peers.json for implementation observations"
        for pid in peer.peers do
          let some rev := approved.lookup pid
            | throw s!"{suite}: unreviewed peer {pid}, register in policy/peers.json"
          check (rev.suites.contains suite)
            s!"{suite}: peer {pid} is not approved for suite {suite} in policy/peers.json"
          usedGrants := usedGrants.insert (pid, suite)
      else
        check peer.peers.isEmpty s!"{suite}: model-only observations must not claim reviewed peer IDs"
      check (!peer.hits.isEmpty) s!"{suite}: missing observations"
      for (name, count) in peer.hits do
        let test := suite ++ "." ++ name
        check (identifier name && !hits.contains test) s!"{test}: invalid or duplicate observation"
        check (count ≤ run.samples) s!"{test}: invalid sample count"
        hits := hits.insert test ⟨count, impl, model⟩
  if requireAllGrants then
    for (pid, rev) in approved do
      for suite in rev.suites do
        check (usedGrants.contains (pid, suite))
          s!"unused peer grant {pid} for suite {suite} in policy/peers.json"
  return hits

structure Counts where
  implementation : Nat := 0
  model : Nat := 0
  combined : Nat := 0
  deriving FromJson, ToJson, BEq, Inhabited

def Counts.total (c : Counts) := c.implementation + c.model + c.combined

/-- Only observations backed by a reviewed external peer earn Interop coverage credit. -/
def Counts.credited (c : Counts) := c.implementation + c.combined

def stages := ["Not Started", "In Progress", "Formalized", "Interop Tested"]

abbrev Fraction := Nat × Nat

structure Score where
  status : String
  pending : Nat
  excluded : Nat := 0
  «partial» : Nat
  spec : Fraction
  impl : Fraction
  interop : Fraction
  byPeer : Counts
  deriving ToJson, Inhabited, BEq

instance : FromJson Score where
  fromJson? j := do
    return {
      status := ← j.getObjValAs? String "status"
      pending := ← j.getObjValAs? Nat "pending"
      excluded := (j.getObjValAs? Nat "excluded").toOption.getD 0
      «partial» := ← j.getObjValAs? Nat "partial"
      spec := ← j.getObjValAs? Fraction "spec"
      impl := ← j.getObjValAs? Fraction "impl"
      interop := ← j.getObjValAs? Fraction "interop"
      byPeer := ← j.getObjValAs? Counts "byPeer"
    }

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
  let allRules := requirements sections
  let excluded := allRules.countP (·.2.exclude.isSome)
  let rules := allRules.filter (·.2.exclude.isNone)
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
  let covered := counts.credited
  let status :=
    if pending == 0 && modeled == rules.length && modeled > 0 then
      if proved == ops.length && proved > 0 && covered == comparable && covered > 0 then "Interop Tested"
      else "Formalized"
    else if modeled + gaps + proved + covered > 0 then "In Progress"
    else "Not Started"
  return ⟨status, pending, excluded, gaps, (modeled, rules.length), (proved, ops.length), (covered, comparable), counts⟩

def measure (key : String) (doc : Document) (symbols : Symbols) (hits : Hits)
    (allDocs : Documents := []) : Check Result := do
  checkEvidence key doc symbols allDocs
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
