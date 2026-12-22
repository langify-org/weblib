import Progress.Catalog

/-! Validate the complete inventory before measuring any coverage. -/
open Lean System
namespace Progress

def digest (text : String) : IO String := do
  let out ← IO.Process.run {cmd := "sha256sum"} text
  return (out.take 64).copy

def outlineHash (ids : List String) := digest ("\n".intercalate ids.mergeSort)

inductive Mode where
  | numbered | headings | draft
  deriving BEq, Inhabited

def Mode.parse : String → Check Mode
  | "numbered" => pure .numbered
  | "headings" => pure .headings
  | "draft" => pure .draft
  | _ => throw "unknown source format"

structure Source extends Pin where
  mode : Mode
  deriving BEq, Inhabited

def Source.decode (v : Ordered) : Check Source := do
  return {toPin := ← v.decode, mode := ← Mode.parse (← v.readAs "format")}

def Source.validate (src : Source) (key : String) : Check Unit := do
  src.toPin.validate key
  if let some name := key.dropPrefix? "whatwg-" then
    let base := s!"https://{name}.spec.whatwg.org/commit-snapshots/"
    check (src.url.startsWith base && src.url.endsWith "/" &&
      hexString ((src.url.dropPrefix base).dropEnd 1).copy 40)
      s!"{key}: pin a WHATWG snapshot from the same standard"
  if key.startsWith "rfc" && key.length > 3 && (key.drop 3).all Char.isDigit then
    check (src.url == s!"https://www.rfc-editor.org/rfc/{key}.html") s!"{key}: wrong RFC"

structure Reference where
  source : Source
  sections : List String

structure Rights where
  terms : String
  use : String
  notice : Option String
  deriving FromJson, Inhabited

structure ReviewedPeer where
  name : String
  url : String
  license : String
  pin : String
  suites : List String
  deriving BEq, Inhabited

abbrev ReviewedPeers := Rows ReviewedPeer

structure Divergence where
  peer : String
  clause : String
  proof : String
  note : String
  deriving BEq, Inhabited

def Divergence.decode (v : Ordered) : Check Divergence := do
  v.schema ["peer", "section", "theorem", "note"] []
  return {
    peer := ← v.readAs "peer", clause := ← v.readAs "section"
    proof := ← v.readAs "theorem", note := ← v.readAs "note"
  }

structure Rule where
  text : String
  spec : List String := []
  gap : Option String := none
  internal : Option String := none
  exclude : Option String := none
  pbt : List String := []
  deriving Inhabited

def Rule.decode (v : Ordered) : Check Rule := do
  v.schema ["text"] ["spec", "gap", "internal", "exclude", "pbt"]
  let evidence := fun key => do
    let some value := (← v.fields).lookup key | return []
    let xs : List String ← value.decode
    check (!xs.isEmpty && names xs) s!"empty or duplicate {key}"
    return xs
  return {text := ← v.readAs "text", spec := ← evidence "spec", pbt := ← evidence "pbt",
          gap := ← v.optional "gap" none, internal := ← v.optional "internal" none,
          exclude := ← v.optional "exclude" none}

inductive Section where
  | classified (kind reason : String)
  | rules (rows : Rows Rule)

def Section.decode (v : Ordered) : Check Section := do
  let fields ← v.fields
  check (!fields.isEmpty) "empty section"
  if let some (kind, reason) := fields.find? (fun p => ["info", "exclude", "pending"].contains p.1) then
    let text ← reason.decode
    check (fields.length == 1 && label text) "give a single reason"
    return .classified kind text
  return .rules (← v.rows Rule.decode)

inductive Evidence where
  | missing
  | candidate (name : String)
  | proved (fn contract proof : String)
  deriving Inhabited

def Evidence.refs : Evidence → List String
  | .missing => []
  | .candidate name => [name]
  | .proved fn contract proof => [fn, contract, proof]

structure Operation where
  text : String
  requirements : List String
  evidence : Evidence := .missing

def Operation.decode (v : Ordered) : Check Operation := do
  v.schema ["text", "requirements"] ["candidate", "function", "contract", "proof"]
  let keys := ((← v.fields).map Prod.fst).filter (fun k => !["text", "requirements"].contains k)
  let evidence ← match keys.mergeSort with
    | [] => pure Evidence.missing
    | ["candidate"] => pure (.candidate (← v.readAs "candidate"))
    | ["contract", "function", "proof"] =>
      pure (.proved (← v.readAs "function") (← v.readAs "contract") (← v.readAs "proof"))
    | _ => throw "incomplete operation evidence"
  return {text := ← v.readAs "text", requirements := ← v.readAs "requirements", evidence}

structure Document where
  name : String
  edition : String
  source : Source
  rights : Rights
  outline : String
  modules : List String
  uses : List String
  comparisons : Rows String
  sections : Rows Section
  operations : Rows Operation
  pendingSections : List String := []
  scopes : Groups := []
  sourceRefs : Rows Reference := []
  excerpts : Rows String := []
  roots : List String := []
  divergences : List Divergence := []

abbrev Documents := Rows Document

def Document.decode (v : Ordered) : Check Document := do
  v.schema ["name", "edition", "url", "rights", "format", "sha256", "outline", "modules",
    "uses", "comparisons", "sections", "operations"]
    ["pendingSections", "scopes", "sourceRefs", "excerpts", "roots", "divergences"]
  let rights ← v.get "rights"
  rights.schema ["terms", "use", "notice"] []
  let sourceRefs ← v.table "sourceRefs" (required := false) fun value => do
    value.schema ["url", "sha256", "format", "sections"] []
    return {source := ← Source.decode value, sections := ← value.readAs "sections" : Reference}
  let roots ← match (← v.fields).lookup "roots" with
    | none => pure []
    | some raw =>
      let xs : List String ← raw.decode
      check (!xs.isEmpty && names xs) "empty or duplicate roots"
      pure xs
  let divergences ← match (← v.fields).lookup "divergences" with
    | none => pure []
    | some raw =>
      let .arr items := raw | throw "divergences: expected a list"
      check (!items.isEmpty) "empty divergences"
      items.mapM Divergence.decode
  return {
    name := ← v.readAs "name", edition := ← v.readAs "edition", source := ← Source.decode v
    rights := ← rights.decode, outline := ← v.readAs "outline"
    modules := ← v.readAs "modules", uses := ← v.readAs "uses"
    comparisons := ← v.table "comparisons" Ordered.decode
    sections := ← v.table "sections" Section.decode
    operations := ← v.table "operations" Operation.decode
    pendingSections := ← v.optional "pendingSections" []
    scopes := ← v.table "scopes" Ordered.decode false
    sourceRefs, excerpts := ← v.table "excerpts" Ordered.decode false
    roots, divergences
  }

def Document.sectionIds (doc : Document) : List String :=
  doc.sections.map Prod.fst ++ doc.pendingSections

def requirements (sections : Rows Section) : Rows Rule :=
  sections.flatMap fun (_, sec) => match sec with
    | .rules rules => rules
    | .classified .. => []

def activeRequirements (sections : Rows Section) : Rows Rule :=
  (requirements sections).filter (·.2.exclude.isNone)

def validSuite (s : String) : Bool :=
  !s.isEmpty && s.all (fun (c : Char) => c.isAlphanum || c == '-')

private def anchor (s : String) : Bool := label s && !s.any Char.isWhitespace

def checkNotice (key : String) (notice : Option String) (text : String) : Check Unit := do
  let some id := notice | return
  let headings := text.lines.toList.filterMap fun line => do
    let h ← line.dropPrefix? "## "
    guard (h.all (fun (c : Char) => c.isAlphanum || c == ' ' || c == '-'))
    return h.copy.toLower.replace " " "-"
  check (label id && headings.count id == 1) s!"{key}: missing or ambiguous third-party notice"

private def validateRule (ref : String) (r : Rule) (comparisons : Rows String) : Check Unit := do
  check (label r.text) s!"{ref}: expected a requirement"
  if let some reason := r.exclude then
    check (label reason && r.spec.isEmpty && r.gap.isNone && r.internal.isNone && r.pbt.isEmpty)
      s!"{ref}: excluded rule must only give text and exclude reason"
  if let some gap := r.gap then
    check (!r.spec.isEmpty && label gap) s!"{ref}: explain partial evidence"
  if let some reason := r.internal then
    check (r.pbt.isEmpty && label reason) s!"{ref}: explain exclusion from PBT"
  for test in r.pbt do
    let [suite, obs] := test.splitOn "." | throw s!"{ref}: unknown test {test}"
    check ((comparisons.lookup suite).isSome && identifier obs) s!"{ref}: unknown test {test}"

def decodePeers (v : Ordered) (knownSuites : List String) : Check ReviewedPeers := do
  let .arr items := v | throw "policy/peers.json: expected a list of peers"
  let mut seen : Std.HashSet String := ∅
  let mut out : ReviewedPeers := []
  for item in items do
    item.schema ["id", "name", "url", "license", "pin", "suites"] []
    let id : String ← item.readAs "id"
    check (identifier id && !seen.contains id) s!"policy/peers.json: invalid or duplicate peer {id}"
    seen := seen.insert id
    let peer : ReviewedPeer := {
      name := ← item.readAs "name", url := ← item.readAs "url"
      license := ← item.readAs "license", pin := ← item.readAs "pin"
      suites := ← item.readAs "suites"
    }
    check (label peer.name && https peer.url && label peer.license && label peer.pin && !peer.pin.contains '\x00')
      s!"policy/peers.json: invalid metadata for {id}"
    check (!peer.suites.isEmpty && names peer.suites && peer.suites.all knownSuites.contains)
      s!"policy/peers.json: invalid suite grants for {id}"
    out := (id, peer) :: out
  return out.reverse

def Document.validate (doc : Document) (key : String) (docs targets suites : List String)
    (peers : ReviewedPeers := []) : Check Unit := do
  doc.source.validate key
  check (label doc.rights.terms && label doc.rights.use) s!"{key}: record source terms and use"
  check (label doc.name && label doc.edition) s!"{key}: missing name or edition"
  check (names doc.modules) s!"{key}: invalid module names"
  check (names doc.uses && doc.uses.all (fun d => d != key && docs.contains d)) s!"{key}: unknown dependency"
  for (name, ref) in doc.sourceRefs do
    check (targets.contains name && !docs.contains name && name != key)
      s!"{key}: reference must be a target without an inventory, use 'uses' for inventories"
    check (!ref.sections.isEmpty && names ref.sections && ref.sections.all anchor) s!"{key}: invalid reference {name}"
    ref.source.validate name
  for (suite, scope) in doc.comparisons do
    check (validSuite suite && suites.contains suite && label scope) s!"{key}: unknown or unexplained comparison {suite}"
  let known := fun id => (doc.sections.lookup id).isSome
  for (id, file) in doc.excerpts do
    check (known id) s!"{key}: unknown excerpt section"
    let error := s!"{key}#{id}: expected an excerpt in the declared Interop suite"
    let ["Interop", suite, name] := file.splitOn "/" | throw error
    check (doc.source.mode == .headings && (doc.comparisons.lookup suite).isSome &&
      !["", ".", ".."].contains name && name.all (fun (c : Char) => c.isAlphanum || "_.-".contains c)) error
  check (names doc.pendingSections && doc.pendingSections.all (fun id => !known id && anchor id))
    s!"{key}: invalid pending sections"
  for (name, ids) in doc.scopes do
    check (label name && names ids && !ids.isEmpty && ids.all known) s!"{key}: invalid section scope {name}"
  let mut seen : Std.HashSet String := ∅
  let mut active : Std.HashSet String := ∅
  let mut hasSpec := false
  for (id, sec) in doc.sections do
    check (anchor id) s!"{key}#{id}: invalid section"
    let .rules rules := sec | continue
    for (name, r) in rules do
      let ref := s!"{key}#{id}/{name}"
      check (identifier name && !seen.contains name) s!"{ref}: duplicate or invalid requirement"
      seen := seen.insert name
      if r.exclude.isNone then active := active.insert name
      if !r.spec.isEmpty then hasSpec := true
      validateRule ref r doc.comparisons
    check (rules.any (·.2.exclude.isNone)) s!"{key}#{id}: classify a wholly excluded section at the section level"
  if hasSpec then
    check (!doc.roots.isEmpty && names doc.roots) s!"{key}: declare roots for Spec evidence"
  else
    check doc.roots.isEmpty s!"{key}: omit roots before adding Spec evidence"
  let mut seenDiv : Std.HashSet (String × String × String) := ∅
  for d in doc.divergences do
    let some rev := peers.lookup d.peer | throw s!"{key}: unknown reviewed peer {d.peer} in divergences"
    check (rev.suites.any fun s => (doc.comparisons.lookup s).isSome)
      s!"{key}: peer {d.peer} is not used by any declared comparison suite"
    check ((doc.sections.lookup d.clause).any (· matches .rules _))
      s!"{key}: divergence section {d.clause} must contain rules"
    let triple := (d.peer, d.clause, d.proof)
    check (label d.proof && label d.note && !seenDiv.contains triple) s!"{key}: invalid or duplicate divergence"
    seenDiv := seenDiv.insert triple
  for (name, op) in doc.operations do
    check (identifier name && label op.text && names op.requirements && !op.requirements.isEmpty &&
      op.requirements.all seen.contains) s!"{key}/{name}: unknown requirement"
    check (op.requirements.all active.contains) s!"{key}/{name}: excluded requirement"
    check (op.evidence.refs.all label) s!"{key}/{name}: incomplete operation evidence"

def checkOutline (key : String) (doc : Document) : IO Unit := do
  ensure (!doc.sections.isEmpty && doc.outline == (← outlineHash doc.sectionIds)) s!"{key}: source section list changed"

def suiteNames : IO (List String) := do
  let mut suites := []
  for entry in ← (FilePath.mk "Interop").readDir do
    let script := entry.path / "check.sh"
    if (← script.pathExists) && !(← script.isDir) then suites := entry.fileName :: suites
  return suites.mergeSort

private def moduleFamilies : IO (List String) := do
  let mut families := []
  for root in ["Spec", "Impl"] do
    for file in ← (FilePath.mk root).walkDir do
      if file.extension == some "lean" then
        let name := file.components[1]!
        families := (name.dropSuffix ".lean").copy :: families
  return families.eraseDups.mergeSort

def loadPeers (root : FilePath) (suites : List String) : IO ReviewedPeers := do
  let peers ← IO.ofExcept <| decodePeers (← Ordered.read (root / "policy/peers.json")) suites
  for (id, peer) in peers do
    let target := root / peer.pin
    ensure (← target.pathExists) s!"policy/peers.json: missing pin path {peer.pin} for {id}"
    let real ← IO.FS.realPath target
    ensure (!(← real.isDir) && root.components.isPrefixOf real.components)
      s!"policy/peers.json: pin path {peer.pin} for {id} must be a tracked file inside repository"
  return peers

def load : IO (Catalog × Documents × ReviewedPeers) := do
  let catalog ← loadCatalog
  let suites ← suiteNames
  let notices ← IO.FS.readFile "THIRD_PARTY_NOTICES.md"
  let root ← IO.FS.realPath "."
  let peers ← loadPeers root suites
  let paths ← (FilePath.mk "standards/inventory").readDir
  let mut docs : Documents := []
  for file in paths.qsort (·.fileName > ·.fileName) do
    if file.path.extension != some "json" then continue
    let key := file.path.fileStem.getD ""
    ensure (catalog.targets.lookup key).isSome s!"unknown inventory target: {key}"
    let v ← Ordered.read file.path
    let doc ← IO.ofExcept <| (Document.decode v).mapError (s!"{key}: {·}")
    docs := (key, doc) :: docs
  ensure (!docs.isEmpty) "no inventories"
  let mut refs : Std.HashMap String Source := ∅
  for (key, doc) in docs do
    IO.ofExcept <| doc.validate key (docs.map Prod.fst) (catalog.targets.map Prod.fst) suites peers
    IO.ofExcept <| checkNotice key doc.rights.notice notices
    checkOutline key doc
    for (name, ref) in doc.sourceRefs do
      ensure (refs.getD name ref.source == ref.source) s!"{name}: conflicting reference editions"
      refs := refs.insert name ref.source
    for (id, file) in doc.excerpts do
      let path := FilePath.mk file
      let suite := root / "Interop" / path.components[1]!
      let real ← IO.FS.realPath path
      ensure (!(← real.isDir) && suite.components.isPrefixOf real.components)
        s!"{key}#{id}: expected an excerpt in the declared Interop suite"
  let owners := (docs.flatMap (·.2.modules)).eraseDups.mergeSort
  let families ← moduleFamilies
  ensure (families == owners) s!"check module ownership: {families.filter (!owners.contains ·)} / {owners.filter (!families.contains ·)}"
  let compared := (docs.flatMap (·.2.comparisons.map Prod.fst)).eraseDups.mergeSort
  ensure (suites == compared) s!"check suite ownership: {suites.filter (!compared.contains ·)} / {compared.filter (!suites.contains ·)}"
  return (catalog, docs, peers)

/-- Breadth-first reverse traversal gives one shortest path per consumer, even in cycles. -/
def dependentPaths (docs : Documents) (root : String) : Check (List (List String)) := do
  let mut users : Std.TreeMap String (Array String) := ∅
  for (key, doc) in docs.mergeSort (fun a b => a.1 ≤ b.1) do
    for dep in doc.uses ++ doc.sourceRefs.map Prod.fst do
      users := users.insert dep ((users.getD dep #[]).push key)
  check ((docs.lookup root).isSome || users.contains root) s!"no inventory or tracked reference for {root}"
  let mut seen := (∅ : Std.HashSet String).insert root
  let mut paths := #[[root]]
  let mut i := 0
  while i < paths.size do
    let path := paths[i]!
    for key in users.getD path.head! #[] do
      unless seen.contains key do
        seen := seen.insert key
        paths := paths.push (key :: path)
    i := i + 1
  return paths.toList.tail!.map List.reverse

end Progress
