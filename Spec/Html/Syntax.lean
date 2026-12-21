import Html.Syntax.Omission

/-! HTML §13.1. These predicates concern authored source. Document layout
is relative to a supplied serialization of the html element. Element
content models, parser acceptance and encoding rules are separate. -/
namespace Html.Syntax

def Legacy (s : String) : Prop :=
  ∃ l keyword r q, Gap l ∧ AsciiMatch keyword "SYSTEM" ∧ Gap r ∧
    q ∈ ["'", "\""] ∧ s = l ++ keyword ++ r ++ q ++ "about:legacy-compat" ++ q

def Doctype (s : String) : Prop :=
  ∃ keyword gap name legacy trailing, AsciiMatch keyword "<!DOCTYPE" ∧ Gap gap ∧
    AsciiMatch name "html" ∧ (legacy = "" ∨ Legacy legacy) ∧ White trailing ∧
    s = keyword ++ gap ++ name ++ legacy ++ trailing ++ ">"

theorem short_doctype : Doctype "<!DOCTYPE html>" := by
  refine ⟨"<!DOCTYPE", " ", "html", "", "", rfl, ?_, rfl, Or.inl rfl, ?_, rfl⟩
  · exact ⟨by decide, by simp [White]; decide⟩
  · simp [White]

def CommentBody (s : String) : Prop :=
  ¬ s.startsWith ">" ∧ ¬ s.startsWith "->" ∧ ¬ s.contains "<!--" ∧
  ¬ s.contains "-->" ∧ ¬ s.contains "--!>" ∧ ¬ s.endsWith "<!-"

def Comment (s : String) : Prop :=
  ∃ data, CommentBody data ∧ s = "<!--" ++ data ++ "-->"

def CData (foreign : Bool) (s : String) : Prop :=
  foreign ∧ ∃ data : String, ¬ data.contains "]]>" ∧ s = "<![CDATA[" ++ data ++ "]]>"

def Target (s : String) : Prop :=
  s.toList.head?.any (fun c => c.isAlpha || c == '_') ∧
  (∀ c ∈ s.toList, c.isAlphanum ∨ c = '-' ∨ c = '_') ∧
  asciiKey s ∉ ["xml", "xml-stylesheet"]

def Instruction (s : String) : Prop :=
  ∃ target gap data closing : String, Target target ∧ White gap ∧
    (data ≠ "" → gap ≠ "") ∧ ¬ data.contains '>' ∧ ¬ data.endsWith "?" ∧
    closing ∈ [">", "?>"] ∧ s = "<?" ++ target ++ gap ++ data ++ closing

/-- Whitespace interspersed with any number of comments. -/
def Misc (s : String) : Prop :=
  ∃ chunks : List String, (∀ part ∈ chunks, White part ∨ Comment part) ∧
    s = String.join chunks

def Layout (root source : String) : Prop :=
  ∃ bom before d after trailing : String, bom ∈ ["", "\uFEFF"] ∧
    Misc before ∧ Doctype d ∧ Misc after ∧ Misc trailing ∧
    source = bom ++ before ++ d ++ after ++ root ++ trailing

theorem Layout.short (root : String) : Layout root ("<!DOCTYPE html>" ++ root) := by
  have empty : Misc "" := ⟨[], by simp, rfl⟩
  exact ⟨"", "", "<!DOCTYPE html>", "", "", by simp, empty, short_doctype, empty, empty, by simp⟩

def EndsRaw (name data : String) : Prop :=
  ∃ c ∈ ['\t', '\n', '\x0c', '\r', ' ', '>', '/'],
    (asciiKey data).contains ("</" ++ asciiKey name ++ String.singleton c)

/-- Text only, excluding nested markup and ignoring element-specific
content models. The two raw modes share the end-tag restriction. -/
def TextFits (k : Kind) (name data : String) : Prop :=
  match k with
  | .void => data = ""
  | .raw => ¬ EndsRaw name data
  | .escapable => ¬ EndsRaw name data ∧ Unambiguous data.toList
  | _ => ¬ data.contains '<' ∧ Unambiguous data.toList

/-- Local restrictions on an intended child sequence. Newlines here are
logical newlines, after accounting for §13.1.3.1 representations. -/
def ContentFits (parent : String) (children : List Neighbor)
    (initialNewline extraNewline : Bool) : Prop :=
  (parent = "table" → Neighbor.html "tr" ∉ children) ∧
  (parent ∈ ["pre", "textarea"] → initialNewline → extraNewline)

end Html.Syntax
