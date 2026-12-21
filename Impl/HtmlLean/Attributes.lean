import Html.Attributes
import Html.NameState

/-! Executable checks for one tag, including continuing duplicate recovery. -/
namespace HtmlLean
open Html

def validName (s : String) : Bool :=
  !s.toList.isEmpty && s.toList.all fun c => decide (NameChar c)

theorem validName_iff (s : String) : validName s = true ↔ ValidName s := by
  simp [validName, ValidName]

def unique (xs : List Attribute) : Bool :=
  decide (xs.map fun a => asciiKey a.name).Nodup

theorem unique_iff (xs : List Attribute) : unique xs = true ↔ Unique xs := by
  simp [unique, Html.unique_iff]

open NameState

def readName : List Char → Result
  | [] => ⟨[], .afterName, []⟩
  | c :: cs =>
    if Reconsume c then ⟨[], .afterName, c :: cs⟩
    else if c = '=' then ⟨[], .beforeValue, cs⟩
    else
      let r := readName cs
      { r with raw := c :: r.raw }

theorem readName_correct (cs : List Char) : Reads cs (readName cs) := by
  induction cs with
  | nil => exact .eof
  | cons c cs ih =>
    rw [readName]
    split
    · exact .delimiter (by assumption)
    split
    · subst c; exact .equals
    · exact .append (by assumption) (by assumption) ih

theorem readName_iff (cs : List Char) (r : Result) : readName cs = r ↔ Reads cs r :=
  ⟨fun h => h ▸ readName_correct cs, (readName_correct cs).unique⟩

/-- On a valid name immediately followed by '=', the scanner reaches the
value with the exact comparison key used by the author rule. -/
theorem readName_value {s : String} (h : ValidName s) (cs : List Char) :
    let r := readName (s.toList ++ '=' :: cs)
    r.name = asciiKey s ∧ r.next = .beforeValue ∧ r.rest = cs := by
  have step := (readName_iff _ _).mpr ((Reads.equals (cs := cs)).prepend _ h.2)
  simp [step, Result.name, tokenKey_eq h]

private def resolve (seen : List String) : List Attribute → List Event
  | [] => []
  | a :: xs =>
    if a.name ∈ seen then .duplicate a.name :: resolve seen xs
    else .keep a :: resolve (a.name :: seen) xs

private theorem resolve_correct (seen : List String) (xs : List Attribute) :
    Resolves seen xs (resolve seen xs) := by
  induction xs generalizing seen with
  | nil => exact .nil
  | cons a xs ih =>
    rw [resolve]
    split
    · exact .repeated (by assumption) (ih _)
    · exact .fresh (by assumption) (ih _)

def recover (xs : List Attribute) : List Event :=
  resolve [] (xs.map Attribute.normalized)

theorem recover_correct (xs : List Attribute) : Recovery xs (recover xs) :=
  resolve_correct _ _

theorem recover_iff (xs : List Attribute) (es : List Event) :
    recover xs = es ↔ Recovery xs es :=
  ⟨fun h => h ▸ recover_correct xs, Resolves.unique (recover_correct xs)⟩

theorem agree {xs : List Attribute} (h : ∀ a ∈ xs, ValidName a.name) :
    duplicates (recover xs) = [] ↔ unique xs = true := by
  rw [unique_iff]
  exact (recover_correct xs).clean_iff h

theorem stable (xs : List Attribute) :
    recover (kept (recover xs)) = (kept (recover xs)).map Event.keep :=
  (recover_correct xs).stable (recover_correct _)

end HtmlLean
