import Progress.Sources
import Std.Time

/-! Rebuild the indexed catalog only on explicit request. Keep acquisition
order and formatting stable so that source changes are visible in review. -/
open Lean Std.Time
namespace Progress

def rfcTargets (xml : String) : IO (Rows Target) := do
  let field := fun (key : String) => s!"*[local-name()='{key}']"
  let mut args := #["sel", "-T", "-t", "-m", "/*/*[local-name()='rfc-entry' and not(*[local-name()='obsoleted-by'])]",
    "-v", field "doc-id"]
  for key in ["current-status", "wg_acronym", "title"] do
    args := args ++ #["-o", "\t", "-v", s!"normalize-space({field key})"]
  let output ← IO.Process.run {cmd := "xmlstarlet", args := args.push "-n"} xml
  let mut targets := #[]
  for line in output.lines do
    let [id, status, wg, title] := line.copy.splitOn "\t"
      | throw <| IO.userError s!"unexpected RFC index row: {line}"
    let mut groups := if status == "INTERNET STANDARD" then ["std"] else []
    if workingGroups.contains wg && ["INTERNET STANDARD", "DRAFT STANDARD", "PROPOSED STANDARD"].contains status then
      groups := groups ++ [wg]
    unless groups.isEmpty do
      let key := id.toLower
      let url := s!"https://www.rfc-editor.org/rfc/{key}.html"
      targets := targets.push (key, {title, url, groups : Target})
  return targets.toList

private def normalize (text : String) : String :=
  let plain := Markup.fold text "" fun acc event => match event with
    | .text s => acc ++ Markup.decode s.copy
    | _ => acc
  " ".intercalate ((plain.split Char.isWhitespace).toList.filterMap fun part =>
    if part.isEmpty then none else some part.copy)

private def linkParts (s : String) : Option (String × String × String) := do
  let rest ← s.trimAsciiStart.dropPrefix? "<a href=\""
  let p ← rest.find? "\">"
  let url := (rest.sliceTo p).copy
  let body := (rest.sliceFrom p).drop 2
  let q ← body.find? "</a>"
  return (url, normalize (body.sliceTo q).copy, ((body.sliceFrom q).drop 4).copy)

private def definitions (group text : String) : Check (Rows Target) := do
  let entries := (text.splitOn "<dt>").drop 1
  let err := s!"{group}: review index markup"
  check (!entries.isEmpty) err
  entries.mapM fun entry => do
    let some (url, title, _) := linkParts entry | throw err
    let key := if group == "whatwg" then ((url.dropPrefix "https://").copy.splitOn ".").headD ""
      else ((url.splitOn "/").reverse[1]?).getD "" |>.toLower
    check (!key.isEmpty && !title.isEmpty && https url) err
    return (group ++ "-" ++ key, {title, url, groups := [group]})

private def annexes (text : String) : Check (Rows Target) := do
  let mut rows := #[]
  for part in (text.splitOn "<a href=\"").drop 1 do
    let some (link, name, rest) := linkParts ("<a href=\"" ++ part) | continue
    let some url := link.dropSuffix? "#Modifications" | continue
    let some n := name.dropPrefix? "UAX #" | continue
    let some body := rest.dropPrefix? "<br>" | throw "review Unicode annex index"
    let some endPos := body.find? "</td>" | throw "review Unicode annex index"
    check (n.toNat?.isSome && https url.copy) "review Unicode annex index"
    let title := name ++ " · " ++ normalize (body.sliceTo endPos).copy
    rows := rows.push ("uax" ++ n.copy, {title, url := url.copy, groups := ["uax"] : Target})
  check (!rows.isEmpty) "review Unicode annex index"
  return rows.toList

def buildCatalog (inputs : Rows String) : IO (Rows Target) := do
  let read := fun key => (inputs.lookup key).getD ""
  let rfcs ← rfcTargets (read "rfc")
  let [_, css] := (read "css").splitOn "id=\"css-official\"" | throw <| IO.userError "review CSS index markup"
  let whatwg ← IO.ofExcept <| definitions "whatwg" (read "whatwg")
  let style ← IO.ofExcept <| definitions "css" ((css.splitOn "<h3").headD "")
  let unicode ← IO.ofExcept <| annexes (read "unicode")
  let targets := rfcs ++ whatwg ++ style ++ unicode
  ensure (names (targets.map Prod.fst)) "duplicate index target"
  return targets

def targetRows (targets : Rows Target) : String :=
  ",\n".intercalate <| targets.map fun (key, t) =>
    "    " ++ quoted key ++ ": {\"title\": " ++ quoted t.title ++ ", \"url\": " ++ quoted t.url ++
    ", \"groups\": [" ++ ", ".intercalate (t.groups.map quoted) ++ "]}"

def refresh : IO Unit := do
  let inputs ← indexes.mapM fun (key, url) => do return (key, ← fetch url)
  let targets ← buildCatalog inputs
  let date := (DateTime.ofTimestampWithZone (← Timestamp.now) .UTC).toPlainDate.toSQLDateString
  let pins ← indexes.mapM fun (key, url) => do
    let hash ← digest ((inputs.lookup key).getD "")
    return "    " ++ quoted key ++ ": {\n      \"url\": " ++ quoted url ++ ",\n      \"sha256\": " ++ quoted hash ++ "\n    }"
  let text := "{\n  \"retrieved\": " ++ quoted date ++ ",\n  \"indexes\": {\n" ++ ",\n".intercalate pins ++
    "\n  },\n  \"targets\": {\n" ++ targetRows targets ++ "\n  }\n}\n"
  IO.FS.writeFile "standards/catalog.json" text

end Progress
