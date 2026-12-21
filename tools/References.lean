import Lean.Data.Json

/-! A bibliography is a directed graph with cycles. Only norm, cites and
series extend the search. The remaining fields are for human review. -/
open Lean
abbrev Graph := Std.TreeMap.Raw String Json
def snapshot := "docs/standards/references.json"
def roots := ["rfc8259", "core", "validation", "rpc"]

def loadGraph (file : String) : IO Graph := do
  IO.ofExcept ((Json.parse (← IO.FS.readFile file)).bind Json.getObj?)

def edges (row : Json) : List (String × String) :=
  ["norm", "cites", "series"].flatMap fun kind =>
    let ids : List String := (row.getObjValAs? _ kind).toOption.getD []
    ids.map (kind, ·)

def rowAt (graph : Graph) (key : String) : IO Json := do
  let some row := graph.get? key | throw (IO.userError s!"missing document {key}")
  return row

/-- Breadth-first traversal stores one shortest path per reachable document. -/
def paths (graph : Graph) (start : String) : IO (Std.TreeMap.Raw String (List (String × String))) := do
  let mut seen := (∅ : Std.TreeMap.Raw String (List (String × String))).insert start [("", start)]
  let mut queue := #[start]
  let mut i := 0
  while i < queue.size do
    let key := queue[i]!
    for (kind, dst) in edges (← rowAt graph key) do
      unless seen.contains dst do
        seen := seen.insert dst ((kind, dst) :: seen.getD key [])
        queue := queue.push dst
    i := i + 1
  return seen

def check (graph seeds : Graph) : IO Unit := do
  for (key, row) in seeds do
    unless (← rowAt graph key) == row do throw (IO.userError s!"changed references at {key}")
  let mut covered : Std.TreeMap.Raw String Unit := ∅
  for root in roots do
    let reach ← paths graph root
    let mut depth := 0
    for (key, path) in reach do
      covered := covered.insert key ()
      depth := max depth (path.length - 1)
    IO.println s!"{root}: {reach.size} nodes including root, max distance {depth}"
  let missing := graph.keys.filter (!covered.contains ·)
  unless missing.isEmpty do throw (IO.userError s!"unreachable nodes: {missing}")
  let rfcs := graph.keys.countP (·.startsWith "rfc")
  let count := graph.toList.foldl (fun n (_, row) => n + (edges row).length) 0
  IO.println s!"{graph.size} nodes, {rfcs} RFCs, {count} traversed edges"

-- Only update calls these external tools. Queries use the checked-in snapshot.
def fetch (url : String) := IO.Process.run {cmd := "curl", args := #["-fsSL", "--max-time", "60", url]}

def catalog : IO Graph := do
  let xml ← fetch "https://www.rfc-editor.org/rfc/rfc-index.xml"
  let mut args := #["sel", "-T", "-N", "r=https://www.rfc-editor.org/rfc-index", "-t",
    "-m", "/r:rfc-index/*", "-v", "r:doc-id", "-o", "\t", "-v", "normalize-space(r:title)"]
  for field in ["is-also", "obsoleted-by", "updated-by"] do
    args := args ++ #["-o", "\t", "-m", s!"r:{field}/r:doc-id", "-v", ".", "-o", " ", "-b"]
  let lines ← IO.Process.run {cmd := "xmlstarlet", args := args.push "-n"} xml
  let ids := fun (s : String) => ((s.toLower.splitOn " ").filter (· != "")).mergeSort
  let mut graph : Graph := ∅
  for line in lines.splitOn "\n" do
    if line.isEmpty then continue
    let [doc, title, series, obsolete, updated] := line.splitOn "\t"
      | throw (IO.userError s!"unexpected RFC index row: {line}")
    let key := doc.toLower
    let mut row := Json.mkObj [("series", toJson (ids series))]
    if key.startsWith "rfc" then
      row := Json.mkObj [("title", toJson title)]
      if !obsolete.isEmpty then row := row.setObjVal! "obsoleted-by" (toJson (ids obsolete))
      if !updated.isEmpty then row := row.setObjVal! "updated-by" (toJson (ids updated))
    graph := graph.insert key row
  return graph

def relations (graph : Graph) (batch : List String) : IO Graph := do
  let host := "https://datatracker.ietf.org"
  let mut url := host ++ "/api/v1/doc/relateddocument/?source__name__in=" ++
    String.intercalate "%2C" batch ++ "&limit=500"
  let mut result := graph
  repeat
    let page ← IO.ofExcept (Json.parse (← fetch url))
    let rows : Array Json ← IO.ofExcept (page.getObjValAs? _ "objects")
    for row in rows do
      let field (name : String) : IO String := do
        let path : String ← IO.ofExcept (row.getObjValAs? _ name)
        return ((path.splitOn "/").filter (· != "")).getLast!
      let rel ← field "relationship"
      unless rel == "refnorm" || rel == "refinfo" do continue
      let key ← field "source"
      let kind := (rel.drop 3).toString
      let current ← rowAt result key
      let old : List String := (current.getObjValAs? _ kind).toOption.getD []
      let links := ((← field "target") :: old).eraseDups.mergeSort
      result := result.insert key (current.setObjVal! kind (toJson links))
    let next ← IO.ofExcept ((page.getObjVal? "meta").bind (·.getObjVal? "next"))
    if next == .null then break
    let path ← IO.ofExcept next.getStr?
    url := if path.startsWith "/" then host ++ path else path
  return result

def update (seeds : Graph) : IO Graph := do
  let index ← catalog
  let mut graph := seeds
  repeat
    let targets := roots ++ graph.toList.flatMap fun (_, row) => (edges row).map Prod.snd
    let batch := ((targets.filter (!graph.contains ·)).eraseDups.mergeSort).take 24
    if batch.isEmpty then break
    IO.println s!"Reading {batch}"
    for key in batch do graph := graph.insert key (← rowAt index key)
    let rfcs := batch.filter (·.startsWith "rfc")
    if !rfcs.isEmpty then graph ← relations graph rfcs
  -- RFC 8259 §14.1 also cites three standards outside the Datatracker.
  let json ← rowAt graph "rfc8259"
  let refs : List String ← IO.ofExcept (json.getObjValAs? _ "norm")
  return graph.insert "rfc8259" (json.setObjVal! "norm" (toJson (refs ++ ["ecma404", "ieee754", "unicode"])))

def render (graph : Graph) : String :=
  let rows := graph.toList.map fun (key, row) =>
    let fields := (row.getObj?.toOption.getD ∅).toList.map fun (k, v) =>
      (toJson k).compress ++ ": " ++ v.pretty 100000
    "  " ++ (toJson key).compress ++ ": {" ++ String.intercalate ", " fields ++ "}"
  "{\n" ++ String.intercalate ",\n" rows ++ "\n}\n"

def main (args : List String) : IO Unit := do
  let seeds ← loadGraph "tools/roots.json"
  if args == ["update"] then
    let graph ← update seeds
    check graph seeds
    IO.FS.writeFile snapshot (render graph)
    return
  let graph ← loadGraph snapshot
  match args.map String.toLower with
  | [] | ["check"] => check graph seeds
  | [src] => IO.println (← rowAt graph src).pretty
  | [src, dst] =>
    let some path := (← paths graph src).get? dst | throw (IO.userError "no path via norm/cites/series")
    for (kind, key) in path.reverse do
      let label := if kind.isEmpty then "" else kind ++ " → "
      let title := ((← rowAt graph key).getObjValD "title").getStr?.toOption.getD ""
      IO.println (label ++ key ++ " " ++ title)
  | _ => throw (IO.userError "use check, update, or ROOT [TARGET]")
