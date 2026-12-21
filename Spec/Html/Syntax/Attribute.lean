import Html.Attributes
import Html.Reference

/-! HTML §§13.1.2.1–3 and 13.1.4. Source spelling is retained, including the
spaces on both sides of '='. These local conditions are separate from the
tokenizer and from the element-specific restrictions on allowed values. -/
namespace Html.Syntax

def whitespace (c : Char) : Bool := c ∈ ['\t', '\n', '\x0c', '\r', ' ']

def White (s : String) : Prop := ∀ c ∈ s.toList, whitespace c

def Gap (s : String) : Prop := s ≠ "" ∧ White s

/-- Input begins just after '&'. The maximal ASCII alphanumeric run
matters here, even if a shorter prefix is a legacy tokenizer key. -/
def AmbiguousAt (xs : List Char) : Prop :=
  let name := xs.takeWhile Char.isAlphanum
  name ≠ [] ∧ (xs.drop name.length).head? = some ';' ∧
    ∀ e ∈ Entities.table, e.1.toList ≠ name ++ [';']

def Unambiguous (cs : List Char) : Prop :=
  ∀ before after, cs = before ++ '&' :: after → ¬ AmbiguousAt after

inductive Quoting where
  | bare | single | double
  deriving DecidableEq, Repr

def Quoting.literal (q : Quoting) (c : Char) : Bool :=
  match q with
  | .bare => !whitespace c && !(c ∈ ['"', '\'', '=', '<', '>', '\x60'])
  | .single => c != '\''
  | .double => c != '"'

def Quoting.wrap (q : Quoting) (s : String) : String :=
  match q with
  | .bare => s
  | .single => "'" ++ s ++ "'"
  | .double => "\"" ++ s ++ "\""

/-- Additional restrictions on literal spelling. Reference expansions
can contain characters forbidden in the raw spelling. -/
def Fits (q : Quoting) (s : String) : Prop :=
  (q = .bare → s ≠ "") ∧ (∀ c ∈ s.toList, q.literal c) ∧ Unambiguous s.toList

inductive Assignment where
  | empty
  | value (beforeEq afterEq : String) (q : Quoting) (raw : String)
  deriving DecidableEq, Repr

def Assignment.render : Assignment → String
  | .empty => ""
  | .value l r q s => l ++ "=" ++ r ++ q.wrap s

def Assignment.bare : Assignment → Bool
  | .value _ _ .bare _ => true
  | _ => false

def Assignment.FitsSource : Assignment → Prop
  | .empty => True
  | .value l r q s => White l ∧ White r ∧ Fits q s

structure Field where
  gap : String := " "
  name : String
  assignment : Assignment := .empty
  deriving Repr

def Field.render (f : Field) := f.gap ++ f.name ++ f.assignment.render

def Field.WellSpelled (f : Field) : Prop :=
  Gap f.gap ∧ ValidName f.name ∧ f.assignment.FitsSource

/-- Preserve raw values as payloads for the name-only recovery theorem. -/
def Field.occurrence (f : Field) : Attribute :=
  ⟨f.name, match f.assignment with | .empty => "" | .value _ _ _ s => s⟩

inductive Kind where
  | void | template | raw | escapable | foreign | normal
  deriving DecidableEq, Repr

/-- The caller supplies the namespace and a known element name. -/
def kind (foreign : Bool) (name : String) : Kind :=
  if foreign then .foreign
  else
    let n := asciiKey name
    if n ∈ ["area", "base", "br", "col", "embed", "hr", "img", "input",
            "link", "meta", "source", "track", "wbr"] then .void
    else if n = "template" then .template
    else if n ∈ ["script", "style"] then .raw
    else if n ∈ ["title", "textarea"] then .escapable
    else .normal

structure Start where
  name : String
  fields : List Field := []
  trailing : String := ""
  slash : Bool := false
  deriving Repr

def Start.render (t : Start) : String :=
  "<" ++ t.name ++ String.join (t.fields.map Field.render) ++ t.trailing ++
    (if t.slash then "/>" else ">")

def Start.attrs (t : Start) := t.fields.map Field.occurrence

def Start.bareLast (t : Start) : Bool :=
  t.fields.getLast?.any fun f => f.assignment.bare

/-- Local syntax relative to a given element. Target resolution and
validity of the element name itself are separate obligations. -/
def Start.FitsElement (t : Start) (foreign : Bool) (element : String) : Prop :=
  AsciiMatch t.name element ∧ (∀ f ∈ t.fields, f.WellSpelled) ∧ Unique t.attrs ∧
  White t.trailing ∧ (t.slash = true →
    kind foreign element ∈ [Kind.void, Kind.foreign] ∧ (t.bareLast → t.trailing ≠ ""))

theorem Start.no_duplicates {t : Start} {foreign element es}
    (h : t.FitsElement foreign element) (recovery : Recovery t.attrs es) :
    duplicates es = [] := by
  apply (recovery.clean_iff ?_).mpr h.2.2.1
  intro a ha
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha
  exact (h.2.1 f hf).2.1

theorem Start.slash_gap {t : Start} {foreign element}
    (h : t.FitsElement foreign element) (slash : t.slash) (bare : t.bareLast) :
    Gap t.trailing := ⟨(h.2.2.2.2 slash).2 bare, h.2.2.2.1⟩

def EndTag (element name trailing : String) (source : String) : Prop :=
  AsciiMatch name element ∧ White trailing ∧ source = "</" ++ name ++ trailing ++ ">"

end Html.Syntax
