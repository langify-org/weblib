import Markup
import Progress.Inventory

/-! Fetching is confined to verify, scaffold and refresh. Offline tests inject
the edition text directly and exercise the same section and excerpt checks. -/
open Lean System
namespace Progress

def fetch (url : String) : IO String := do
  ensure (url.startsWith "https://") s!"expected HTTPS: {url}"
  IO.Process.run {cmd := "curl", args := #["--disable", "-fsSL", "--globoff", "--proto", "=https",
    "--compressed", "--max-time", "45", "--retry", "2", "-A", "Weblib/1.0", "--", url]}

private def digits (s : String) : Bool := !s.isEmpty && s.all Char.isDigit

private def numbered (id : String) : Bool :=
  match id.splitOn "." with
  | [] => false
  | first :: rest =>
    let sec := first.startsWith "section-" && digits (first.drop 8).copy
    let app := first.startsWith "appendix-" && first.length == 10 && first.back.isUpper
    (sec || app) && rest.all digits

private def draftId (line : String.Slice) : Option String := do
  let n := line.takeWhile (fun (c : Char) => c.isDigit || c == '.')
  let body := line.dropPrefix n
  guard (n.endsWith "." && body.startsWith " " && !body.trimAscii.isEmpty)
  let id := (n.dropEnd 1).copy
  guard ((id.splitOn ".").all digits)
  return "section-" ++ id

private structure Outline where
  ids : Array String := #[]
  heading : Option String := none
  pre : Option String := none
  blocks : Rows String := []

private def cleanBlock (text : String) : String :=
  ((text.replace "\r\n" "\n").dropWhile (· == '\n') |>.dropEndWhile (· == '\n')).copy

private def htmlOutline (text : String) (mode : Mode) (excerpts : Rows String) : Outline :=
  Markup.fold text {} fun state event => Id.run do
    match event with
    | .start tag attrs =>
      let heading := ["h1", "h2", "h3", "h4", "h5", "h6"].contains tag
      let id := attrs.lookup "id"
      let mut out := state
      if heading then out := {out with heading := id, pre := none}
      if tag == "pre" && state.heading.any (fun k => (excerpts.lookup k).isSome) then
        out := {out with pre := some ""}
      if let some anchor := id then
        if !anchor.isEmpty && (if mode == .numbered then numbered anchor else heading) then
          out := {out with ids := out.ids.push anchor}
      return out
    | .text t =>
      if let some block := state.pre then return {state with pre := some (block ++ Markup.decode t.copy)}
    | .stop "pre" =>
      if let (some heading, some text) := (state.heading, state.pre) then
        return {state with pre := none, blocks := (heading, cleanBlock text) :: state.blocks}
    | _ => pure ()
    return state

def anchors (text : String) (mode : Mode) (excerpts : Rows String := []) : IO (List String) := do
  let outline := if mode == .draft then
      {ids := (text.lines.toList.filterMap draftId).toArray : Outline}
    else htmlOutline text mode excerpts
  for (sectionId, file) in excerpts do
    let expected := cleanBlock (← IO.FS.readFile file)
    ensure (!expected.isEmpty && outline.blocks.contains (sectionId, expected))
      s!"{file}: excerpt differs from the source at #{sectionId}"
  let ids := outline.ids.toList
  ensure (!ids.isEmpty && (Std.HashSet.ofList ids).size == ids.length) "empty or ambiguous section list"
  return ids

def verify (key : String) (doc : Document) (get : String → IO String := fetch) : IO Unit := do
  let data ← get doc.source.url
  let ids ← anchors data doc.source.mode doc.excerpts
  let old := Std.HashSet.ofList doc.sectionIds
  let new := Std.HashSet.ofList ids
  let missing := doc.sectionIds.filter (!new.contains ·)
  let added := ids.filter (!old.contains ·)
  ensure (missing.isEmpty && added.isEmpty) s!"{key}: removed {missing}, new {added}"
  ensure ((← digest data) == doc.source.sha256) s!"{key}: content changed, review before adopting"
  IO.println s!"{key}: SHA-256 and {ids.length} sections verified"
  for (name, ref) in doc.sourceRefs do
    let data ← get ref.source.url
    let anchors' ← anchors data ref.source.mode
    let missing := ref.sections.filter (!anchors'.contains ·)
    ensure missing.isEmpty s!"{key}: {name} missing referenced sections {missing}"
    ensure ((← digest data) == ref.source.sha256) s!"{key}: {name} reference content changed"
    IO.println s!"{key} → {name}: SHA-256 and {ref.sections.length} referenced sections verified"

def quoted (s : String) : String := (toJson s).compress

def scaffold (name edition url format : String) : IO String := do
  let mode ← IO.ofExcept (Mode.parse format)
  let data ← fetch url
  let ids ← anchors data mode
  let hash ← digest data
  let outline ← outlineHash ids
  let fields := [("name", name), ("edition", edition), ("url", url), ("format", format)]
  let header := fields.map fun (k, v) => "  " ++ quoted k ++ ": " ++ quoted v ++ ","
  let sections := ids.map fun id =>
    "    " ++ quoted id ++ ": {\n      \"pending\": \"Classify this section\"\n    }"
  return "\n".intercalate (["{"] ++ header ++ [
    "  \"rights\": {", "    \"terms\": \"\",", "    \"use\": \"\",", "    \"notice\": null", "  },",
    s!"  \"sha256\": \"{hash}\",", s!"  \"outline\": \"{outline}\",",
    "  \"sections\": {", ",\n".intercalate sections, "  },", "  \"operations\": {},", "  \"modules\": [],",
    "  \"uses\": [],", "  \"comparisons\": {}", "}"])

end Progress
