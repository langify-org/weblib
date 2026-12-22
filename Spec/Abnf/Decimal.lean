import Abnf

/-! Positional value and strict interpretation of ASCII decimal digits.
Consumers supply their own rules for empty strings and leading zeros. -/
namespace Abnf.Decimal

/-- The caller has already checked the digit syntax. -/
def value (digits : List Char) : Nat :=
  digits.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0

/-- One or more ASCII digits, with leading zeros allowed. -/
def Represents (s : String) (n : Nat) : Prop :=
  s.toList ≠ [] ∧ (∀ c ∈ s.toList, '0' ≤ c ∧ c ≤ '9') ∧ value s.toList = n

def parse (s : String) : Option Nat :=
  let cs := s.toList
  if !cs.isEmpty && cs.all Char.isDigit then some (value cs) else none

theorem parse_iff : parse s = some n ↔ Represents s n := by
  simp [parse, Represents, Char.isDigit, Char.le_def, and_assoc]

/-- The ABNF rule `*DIGIT` also accepts the empty string. This requires
the grammar's DIGIT rule to have its core meaning. -/
theorem star_iff {g : Grammar} {s : String} (digit : g.lookup "digit" = some (.range 48 57)) :
    Derives g (.rep 0 none (.ref "digit")) (s.toList.map Char.toNat) ↔
      s = "" ∨ ∃ n, Represents s n := by
  have expand : ∀ xs, Derives g (.rep 0 none (.ref "digit")) xs ↔
      Derives g (.rep 0 none (.range 48 57)) xs := by
    intro xs
    simp only [Derives.rep_iff, Derives.ref_iff digit]
  rw [expand, Derives.star_range_iff]
  by_cases h : s = ""
  · simp [h]
  · simp [Represents, h]
    rfl

end Abnf.Decimal
