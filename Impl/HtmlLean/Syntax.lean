import HtmlLean.Attributes
import Html.Syntax.Attribute

namespace HtmlLean
open Html Html.Syntax

def ambiguousAt (xs : List Char) : Bool :=
  let name := xs.takeWhile Char.isAlphanum
  !name.isEmpty && (xs.drop name.length).head? == some ';' &&
    Entities.table.all fun e => e.1.toList != name ++ [';']

theorem ambiguousAt_iff (xs : List Char) : ambiguousAt xs = true ↔ AmbiguousAt xs := by
  simp [ambiguousAt, AmbiguousAt, and_assoc]

def unambiguous : List Char → Bool
  | [] => true
  | c :: cs => (c != '&' || !ambiguousAt cs) && unambiguous cs

private theorem split_amp (c : Char) (cs : List Char) :
    Unambiguous (c :: cs) ↔ (c = '&' → ¬ AmbiguousAt cs) ∧ Unambiguous cs := by
  constructor
  · intro h
    exact ⟨fun e => h [] cs (by simp [e]), fun l r e => h (c :: l) r (by simp [e])⟩
  · rintro ⟨hd, tl⟩ l r e
    cases l with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      exact hd rfl
    | cons _ l => exact tl l r (List.cons.inj e).2

theorem unambiguous_iff (xs : List Char) : unambiguous xs = true ↔ Unambiguous xs := by
  induction xs with
  | nil => simp [unambiguous, Unambiguous]
  | cons c cs ih =>
    rw [split_amp, unambiguous, Bool.and_eq_true, ih, ← ambiguousAt_iff]
    by_cases h : c = '&' <;> simp [h]

def fits (q : Quoting) (s : String) : Bool :=
  (q != .bare || s != "") && s.toList.all q.literal && unambiguous s.toList

theorem fits_iff (q : Quoting) (s : String) : fits q s = true ↔ Fits q s := by
  cases q <;> simp [fits, Fits, unambiguous_iff, and_assoc]

def white (s : String) : Bool := s.toList.all whitespace

theorem white_iff (s : String) : white s = true ↔ White s := by simp [white, White]

def assignment : Assignment → Bool
  | .empty => true
  | .value l r q s => white l && white r && fits q s

theorem assignment_iff (a : Assignment) : assignment a = true ↔ a.FitsSource := by
  cases a <;> simp [assignment, Assignment.FitsSource, white_iff, fits_iff, and_assoc]

def wellSpelled (f : Field) : Bool :=
  f.gap != "" && white f.gap && validName f.name && assignment f.assignment

theorem wellSpelled_iff (f : Field) : wellSpelled f = true ↔ f.WellSpelled := by
  simp [wellSpelled, Field.WellSpelled, Gap, white_iff, validName_iff, assignment_iff, and_assoc]

def fitsElement (t : Start) (foreign : Bool) (element : String) : Bool :=
  asciiKey t.name == asciiKey element && t.fields.all wellSpelled && unique t.attrs &&
    white t.trailing && (!t.slash || (decide (kind foreign element ∈ [Kind.void, Kind.foreign]) &&
      (!t.bareLast || t.trailing != "")))

theorem fitsElement_iff (t : Start) (foreign : Bool) (element : String) :
    fitsElement t foreign element = true ↔ t.FitsElement foreign element := by
  cases hs : t.slash <;> cases hb : t.bareLast <;>
    simp [fitsElement, Start.FitsElement, AsciiMatch, unique_iff, wellSpelled_iff, white_iff, hs, hb, and_assoc]

end HtmlLean
