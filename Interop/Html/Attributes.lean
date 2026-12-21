import HtmlLean
import Lean.Data.Json

/-! Test adapter for a single-line start tag with space-separated name=value
fields and bare alphanumeric values. The envelope and column calculations
are test code. The name state and duplicate decisions come from HtmlLean. -/
open Html Lean

private def observe (s : String) : Option Json := do
  guard (s.startsWith "<" && s.endsWith ">")
  let tag :: fields := ((s.drop 1).dropEnd 1).toString.splitOn " " | none
  guard (tag.toList.all Char.isAlpha && !tag.isEmpty)
  let mut column := tag.length + 3
  let mut occurrences := #[]
  let mut columns := #[]
  for field in fields do
    let r := HtmlLean.readName field.toList
    guard (r.next == .beforeValue && !r.raw.isEmpty && r.errors.isEmpty)
    guard (!r.rest.isEmpty && r.rest.all Char.isAlphanum)
    occurrences := occurrences.push (Attribute.mk (String.ofList r.raw) (String.ofList r.rest))
    columns := columns.push (column + r.raw.length)
    column := column + field.length + 1
  let trace := HtmlLean.recover occurrences.toList
  let mut errors := #[]
  for event in trace, col in columns do
    if let .duplicate _ := event then
      errors := errors.push (Json.mkObj [("code", toJson "duplicate-attribute"),
        ("line", toJson 1), ("col", toJson col)])
  let attrs := Json.mkObj ((kept trace).map fun a => (a.name, toJson a.value))
  let token := Json.arr #[toJson "StartTag", toJson (asciiKey tag), attrs]
  return Json.mkObj [("output", Json.arr #[token]), ("errors", Json.arr errors)]

def main (args : List String) : IO Unit := do
  let [s] := args | throw (IO.userError "expected one start tag")
  let some result := observe s | throw (IO.userError "outside the adapter's input fragment")
  IO.println result.compress
