import Html.Parser.Forest

/-! HTML §§4.10.7, 4.10.10 and 4.10.17. Snapshot of selectedcontent
after parsing, without user edits, dirty options or intervening mutations.
Selection uses tree order and the selected attributes on original options. -/
namespace Html.Parser.Selection

structure Choice where
  attrs : List Attribute
  children : List Dom
  disabled : Bool
  deriving Repr

def has (a : List Attribute) (name : String) := a.any (·.name == name)

def Choice.selected (c : Choice) := has c.attrs "selected"

/-- Descendant walk, with the exclusion boundaries for a select's list
of options. Template contents belong to a separate fragment. -/
def options (group disabled : Bool) : Dom → List Choice
  | .element e cs =>
    if e.is "option" then [⟨e.attrs, cs, disabled || has e.attrs "disabled"⟩]
    else if e.among ["select", "hr", "datalist", "selectedcontent"] then []
    else if e.is "optgroup" then
      if group then [] else (cs.map (options true (has e.attrs "disabled"))).flatten
    else (cs.map (options group disabled)).flatten
  | _ => []

def displaySize (s : Element) : Nat :=
  let raw := ((s.attr "size").getD "").toList.dropWhile Syntax.whitespace
  let raw := if raw.head? == some '+' then raw.drop 1 else raw
  let size := (String.ofList (raw.takeWhile Char.isDigit)).toNat?
  size.getD (if has s.attrs "multiple" then 4 else 1)

def single (size : Nat) (xs : List Choice) : Option Choice :=
  match xs.reverse.find? Choice.selected with
  | some x => some x
  | none => if size == 1 then xs.find? (fun c => !c.disabled) else none

theorem last_selected (size : Nat) (before after : List Choice) (c : Choice)
    (yes : c.selected) (no : ∀ x ∈ after, x.selected = false) :
    single size (before ++ c :: after) = some c := by
  have h : after.reverse.find? Choice.selected = none :=
    List.find?_eq_none.mpr (by simpa using no)
  simp [single, List.find?_append, h, yes]

def excluded (e : Element) : Bool :=
  e.among ["script", "frame", "iframe", "embed", "object"] || (e.ns == .svg && e.name == "script")

def clone : Dom → List Dom
  | .element e cs => if excluded e then [] else [.element e (cs.map clone).flatten]
  | .template attrs cs => [.template attrs (cs.map clone).flatten]
  | d => [d]

def clones (e : Element) (xs : List Choice) : List Dom :=
  if has e.attrs "multiple" then
    xs.map fun c => .element {name := "option", attrs := c.attrs} (c.children.map clone).flatten
  else match single (displaySize e) xs with
    | none => []
    | some c => (c.children.map clone).flatten

/-- An option, another select or another selectedcontent ancestor
disables the target. -/
def project (content : List Dom) : Dom → Dom
  | .element e cs =>
    if e.is "selectedcontent" then .element e content
    else if e.among ["option", "select"] then .element e cs
    else .element e (cs.map (project content))
  | d => d

def finish (blocked : Bool) : Dom → Dom
  | .element e cs =>
    let nested := blocked || e.among ["option", "select", "selectedcontent"]
    let children := cs.map (finish nested)
    if e.is "select" && !blocked then
      let xs := (children.map (options false false)).flatten
      .element e (children.map (project (clones e xs)))
    else .element e children
  | .template a cs => .template a (cs.map (finish false))
  | d => d

end Html.Parser.Selection
