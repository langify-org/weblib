import Progress.Inventory

/-! Validate the proof auditor's public declarations, kernel-checked `↔`
decision shapes, and measured observations before assigning credit. -/
open Lean System
namespace Progress

structure IffShape where
  lhs : List String
  rhs : List String
  premises : List String := []
  unreferencedPremise : Bool := false
  deriving FromJson, Inhabited

structure Symbol where
  file : String
  line : Nat
  module : String := ""
  «theorem» : Bool
  typeRefs : List String
  iff : Option IffShape := none
  deriving FromJson

abbrev Symbols := Std.TreeMap String Symbol

def readSymbols (path : FilePath) : IO Symbols := do
  let data ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let fields ← IO.ofExcept data.getObj?
  let mut symbols := ∅
  for (k, v) in fields do
    symbols := symbols.insert k (← IO.ofExcept (fromJson? v))
  return symbols

private def allowedScope (key : String) (doc : Document) (allDocs : Documents) :
    Std.HashSet String × Std.HashSet String := Id.run do
  let table := (key, doc) :: allDocs.filter (·.1 != key)
  let mut docs : Std.HashSet String := {key}
  let mut mods : Std.HashSet String := ∅
  let mut queue : Array String := #[key]
  let mut i := 0
  while i < queue.size do
    if let some d := table.lookup queue[i]! then
      for m in d.modules do
        mods := mods.insert m
      for dep in d.uses do
        unless docs.contains dep do
          docs := docs.insert dep
          queue := queue.push dep
    i := i + 1
  return (docs, mods)

def checkEvidence (key : String) (doc : Document) (symbols : Symbols) (allDocs : Documents := []) :
    Check Unit := do
  let (allowedDocs, allowedMods) := allowedScope key doc allDocs
  let resolve := fun (name kind : String) => do
    let some decl := symbols[name]? | throw s!"{key}: missing Lean {kind} {name}"
    check (kind == "declaration" || decl.theorem == (kind == "theorem")) s!"{key}: missing Lean {kind} {name}"
    if kind == "contract" then
      check (decl.file.startsWith "Spec/") s!"{key}: {kind} outside Spec: {name}"
    check (allowedMods.contains decl.module)
      s!"{key}: {name} belongs outside declared modules and uses"
    return decl
  let utf8Builtins :=
    if allowedDocs.contains "rfc3629" then ["String.toUTF8", "String.fromUTF8?", "ByteArray.validateUTF8"]
    else []
  let rules := activeRequirements doc.sections
  for (name, rule) in rules do
    unless rule.spec.isEmpty do
      let mut hasDef := false
      for dName in rule.spec do
        let decl ← resolve dName "declaration"
        check (decl.file.startsWith "Spec/") s!"{key}/{name}: include a definition and use only Spec evidence"
        if !decl.theorem then
          hasDef := true
      check hasDef s!"{key}/{name}: include a definition and use only Spec evidence"
  let table := (key, doc) :: allDocs.filter (·.1 != key)
  let mut trackedSpecs : Std.HashSet String := ∅
  for docId in allowedDocs do
    if let some d := table.lookup docId then
      for (_, r) in activeRequirements d.sections do
        for s in r.spec do trackedSpecs := trackedSpecs.insert s
  for (name, dec) in doc.decisions do
    let thm ← resolve dec.iff "theorem"
    discard <| resolve dec.contract "contract"
    check (trackedSpecs.contains dec.contract)
      s!"{key}/{name}: spec {dec.contract} is not linked to a tracked requirement"
    -- These built-ins are named directly in the audited theorem type.
    unless utf8Builtins.contains dec.fn do
      discard <| resolve dec.fn "function"
    check (dec.fn != dec.contract) s!"{key}/{name}: decision function and spec must differ"
    let some shape := thm.iff
      | throw s!"{key}/{name}: {dec.iff} must conclude with a bidirectional equivalence (↔)"
    check (!shape.unreferencedPremise)
      s!"{key}/{name}: {dec.iff} has a vacuous or unreferenced Prop hypothesis"
    let pureSpecSide := fun (refs : List String) =>
      refs.contains dec.contract && !refs.contains dec.fn &&
      refs.all fun r => match symbols[r]? with | some sym => sym.file.startsWith "Spec/" | none => r != dec.fn
    let fnSide := fun (refs : List String) =>
      refs.contains dec.fn && !refs.contains dec.contract
    check ((fnSide shape.lhs && pureSpecSide shape.rhs) || (fnSide shape.rhs && pureSpecSide shape.lhs))
      s!"{key}/{name}: {dec.iff} must separate {dec.fn} on one side of ↔ and pure Spec {dec.contract} on the other"
  let hasDecideMod := doc.modules.any fun m =>
    m != "JsonData" && symbols.values.any (fun sym => sym.module == m && sym.file.startsWith "Decide/")
  check (!hasDecideMod || !doc.decisions.isEmpty)
    s!"{key}: register audited ↔ decisions for Decide modules"
  for div in doc.divergences do
    let thm ← resolve div.proof "theorem"
    check (thm.file.startsWith "Spec/")
      s!"{key}: divergence theorem {div.proof} must live in Spec"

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
  peers : List String := []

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
      check (!peer.hits.isEmpty) s!"{suite}: missing observations"
      let positive := peer.hits.any (·.2 > 0)
      if impl then
        check (!peer.peers.isEmpty && names peer.peers)
          s!"{suite}: list reviewed peer IDs from policy/peers.json for implementation observations"
        for pid in peer.peers do
          let some rev := approved.lookup pid
            | throw s!"{suite}: unreviewed peer {pid}, register in policy/peers.json"
          check (rev.suites.contains suite)
            s!"{suite}: peer {pid} is not approved for suite {suite} in policy/peers.json"
          if positive then
            usedGrants := usedGrants.insert (pid, suite)
      else
        check peer.peers.isEmpty s!"{suite}: model-only observations must not claim reviewed peer IDs"
      for (name, count) in peer.hits do
        let test := suite ++ "." ++ name
        check (identifier name && !hits.contains test) s!"{test}: invalid or duplicate observation"
        check (count ≤ run.samples) s!"{test}: invalid sample count"
        hits := hits.insert test ⟨count, impl, model, if impl then peer.peers else []⟩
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
  interop : Fraction
  peers : Nat := 0
  bugs : Nat := 0
  contracts : Nat := 0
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
      interop := ← j.getObjValAs? Fraction "interop"
      peers := (j.getObjValAs? Nat "peers").toOption.getD 0
      bugs := (j.getObjValAs? Nat "bugs").toOption.getD 0
      contracts := (j.getObjValAs? Nat "contracts").toOption.getD 0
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

def score (key : String) (sections : Rows Section) (hits : Hits)
    (divergences : List Divergence := []) (remaining := 0) : Check Score := do
  let sectionIds := sections.map Prod.fst
  let allRules := requirements sections
  let excluded := allRules.countP (·.2.exclude.isSome)
  let rules := allRules.filter (·.2.exclude.isNone)
  let pending := remaining + sections.countP (fun p => p.2 matches .classified "pending" _)
  let modeled := rules.countP (fun p => !p.2.spec.isEmpty && p.2.gap.isNone)
  let gaps := rules.countP (·.2.gap.isSome)
  let comparable := rules.countP (·.2.internal.isNone)
  let mut counts : Counts := {}
  let mut peerSet : Std.HashSet String := ∅
  for (name, rule) in rules do
    if rule.pbt.isEmpty then continue
    let observations ← rule.pbt.mapM fun test => do
      let some hit := hits[test]? | throw s!"{key}/{name}: observations missing: {test}"
      return hit
    for obs in observations do
      if obs.count > 0 then
        for pid in obs.peers do peerSet := peerSet.insert pid
    if observations.all (·.count > 0) then
      let impl := observations.any (·.implementation)
      let model := observations.any (·.model)
      if impl && model then counts := {counts with combined := counts.combined + 1}
      else if impl then counts := {counts with implementation := counts.implementation + 1}
      else counts := {counts with model := counts.model + 1}
  let scopedDivs := divergences.filter fun d => sectionIds.contains d.clause
  for d in scopedDivs do peerSet := peerSet.insert d.peer
  let bugs := scopedDivs.countP (·.kind == "bug")
  let contracts := scopedDivs.countP (·.kind == "contract")
  let covered := counts.credited
  let status :=
    if pending == 0 && modeled == rules.length && modeled > 0 then
      if covered == comparable && covered > 0 then "Interop Tested"
      else "Formalized"
    else if modeled + gaps + covered > 0 then "In Progress"
    else "Not Started"
  return ⟨status, pending, excluded, gaps, (modeled, rules.length), (covered, comparable),
    peerSet.size, bugs, contracts, counts⟩

def measure (key : String) (doc : Document) (symbols : Symbols) (hits : Hits)
    (allDocs : Documents := []) : Check Result := do
  checkEvidence key doc symbols allDocs
  let whole ← score key doc.sections hits doc.divergences doc.pendingSections.length
  check (whole.byPeer.credited == 0 || !doc.decisions.isEmpty)
    s!"{key}: Interop coverage requires audited ↔ decisions"
  let scopes ← doc.scopes.mapM fun (name, ids) => do
    let selected := doc.sections.filter (ids.contains ·.1)
    return (name, ← score key selected hits doc.divergences)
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
