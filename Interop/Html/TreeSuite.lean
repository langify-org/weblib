import HtmlTestHost
import HtmlLean.Parser
import Lean.Data.Json

/-! Send complete trees to the WPT comparison. Formatting and UTF-16
ordering of attributes are handled outside the parser. -/
open Html Html.Parser Lean

private def context (s : String) : Element :=
  if s.startsWith "svg " then {name := (s.drop 4).toString, ns := .svg}
  else if s.startsWith "math " then {name := (s.drop 5).toString, ns := .math}
  else {name := s}

private def attrList (ns : Namespace) (attrs : List Attribute) :=
  toJson (attrs.map fun a =>
    let (space, name) := expandedName ns a.name
    (space.elim name (fun p => p ++ " " ++ name), a.value))

private def tag (e : Element) := match e.ns with
  | .html => e.name
  | .svg => "svg " ++ e.name
  | .math => "math " ++ e.name

private def encode : Dom → Json
  | .element e cs => .arr #[toJson "element", toJson (tag e), attrList e.ns e.attrs, toJson (cs.map encode)]
  | .template a cs => .arr #[toJson "template", toJson "template", attrList .html a, toJson (cs.map encode)]
  | .text v => toJson ["text", v]
  | .misc (.comment v) => toJson ["comment", v]
  | .misc (.instruction n d) => toJson ["pi", n, d]
  | .misc (.doctype n p s) => toJson ["doctype", n, p, s]

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let cases ← IO.ofExcept (Json.parse input >>= fromJson? (α := Array (String × Bool × Bool × Option String)))
  for (s, scripting, host, name) in cases do
    let cfg : Config := {scripting, context := name.map context}
    let some result := (if host then TestHost.parse s cfg else some (HtmlLean.parse s cfg))
      | IO.println (toJson "unsupported host operation").compress; continue
    unless Arena.checkLinks result.tree.arena do
      IO.println (toJson "inconsistent parent or child pointer").compress
      continue
    let some tree := result.dom
      | IO.println (toJson "inconsistent tree").compress; continue
    IO.println (toJson (tree.map encode)).compress
