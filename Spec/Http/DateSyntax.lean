import Http.Grammar

/-!
# Typed HTTP-date syntax
RFC 9110 §5.6.7. Derive the syntax, parser and printer from the very
same productions. Each abbreviation below exposes a subtree to code
that decodes it. Fixed-width repetitions are vectors. The order of
the name alternatives is ISO weekday order and calendar month order.
-/

namespace Http.Date
open Abnf

def syntaxTree := codec grammar "HTTP-date"
def imf := codec grammar "IMF-fixdate"
def rfc850 := codec grammar "rfc850-date"
def asctime := codec grammar "asctime-date"
def shortName := codec grammar "day-name"
def longName := codec grammar "day-name-l"
def month := codec grammar "month"
def time := codec grammar "time-of-day"

abbrev Digit := Codec.Terminal 48 57
abbrev Digits := Vector Digit
abbrev Literal (b : Nat) := Codec.Terminal b b

def literal (b : Nat) : Literal b := ⟨b, by simp⟩

/-- Number the alternatives of a finite ABNF enumeration, without
repeating their literals or introducing partial lookups. -/
structure Labels (α : Type) (n : Nat) where
  index : α → Fin n
  get : Fin n → α
  get_index : ∀ a, get (index a) = a
  index_get : ∀ i, index (get i) = i

namespace Labels

private def first [Inhabited α] [Subsingleton α] : Labels α 1 where
  index _ := 0
  get _ := default
  get_index _ := Subsingleton.elim ..
  index_get _ := Subsingleton.elim ..

private def snoc [Inhabited β] [Subsingleton β] (t : Labels α n) : Labels (Sum α β) (n+1) where
  index := Sum.elim (fun x => (t.index x).castSucc) (fun _ => Fin.last n)
  get := Fin.lastCases (motive := fun _ => Sum α β) (.inr default) (fun i => .inl (t.get i))
  get_index := by
    rintro (x | y)
    · simp [Fin.lastCases_castSucc, t.get_index]
    · simp [Fin.lastCases_last, Subsingleton.elim (default : β) y]
  index_get := by
    intro i
    cases i using Fin.lastCases <;> simp [t.index_get]

local instance (n : Nat) : Inhabited (Codec.range (g := grammar) n n).Value := ⟨literal n⟩

local instance (n : Nat) : Subsingleton (Codec.range (g := grammar) n n).Value where
  allEq := by
    change ∀ x y : Literal n, x = y
    intro x y
    exact Subtype.ext (by have := x.property; have := y.property; omega)

local instance (a : Codec grammar x) (b : Codec grammar y)
    [Inhabited a.Value] [Inhabited b.Value] : Inhabited (a.seq b).Value :=
  inferInstanceAs (Inhabited (a.Value × b.Value))

local instance (a : Codec grammar x) (b : Codec grammar y)
    [Subsingleton a.Value] [Subsingleton b.Value] : Subsingleton (a.seq b).Value :=
  inferInstanceAs (Subsingleton (a.Value × b.Value))

/-- January is index zero. -/
def months : Labels month.Value 12 :=
  first.snoc.snoc.snoc.snoc.snoc.snoc.snoc.snoc.snoc.snoc.snoc

/-- Monday is index zero in both tables. -/
def shortDays : Labels shortName.Value 7 := first.snoc.snoc.snoc.snoc.snoc.snoc

def longDays : Labels longName.Value 7 := first.snoc.snoc.snoc.snoc.snoc.snoc

end Labels

end Http.Date
