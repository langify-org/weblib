import Http.Language

/-!
# Exact preferences (RFC 9110, June 2022, §§10.1.4, 12.4.2)

Keep the decimal point even in "0." and "1.". A semantic value is
an integer number of thousandths. Use cross multiplication to relate
it to the source digits, with no rounding or fixed-width arithmetic.
IETF RFC 9110. See THIRD_PARTY_NOTICES.md.
-/
namespace Http

abbrev Quality := Fin 1001

structure Quality.Wire where
  one : Bool
  fraction : Option (List Char)
  deriving Repr, DecidableEq

namespace Grammar

def qvalue : Rule Quality.Wire :=
  let branch := fun (one : Bool) (digit : Rule Char) =>
    (right (char (if one then '1' else '0'))
      (opt (right (char '.') (upto digit 3)))).map fun ds => Quality.Wire.mk one ds
  (branch false (.atom Char.isDigit)).alt (branch true (char '0'))

def weight : Rule Quality.Wire :=
  right ows (right (char ';') (right ows (right (insensitive "q=") qvalue)))

end Grammar

namespace Quality

def Syntax (s : String) (w : Wire) : Prop := Grammar.Reads Grammar.qvalue s w

def Wire.digits (w : Wire) : List Char := w.fraction.getD []

/-- This is also the recommended input domain of a configuration UI. -/
def Wire.Valid (w : Wire) : Prop :=
  w.digits.length ≤ 3 ∧
  ∀ c ∈ w.digits, '0' ≤ c ∧ c ≤ '9' ∧ (w.one → c = '0')

def Wire.Represents (w : Wire) (q : Quality) : Prop :=
  w.Valid ∧ q.val * 10 ^ w.digits.length =
    (if w.one then 1000 else 0) * 10 ^ w.digits.length + 1000 * Abnf.Decimal.value w.digits

theorem Wire.Represents.unique (a : Wire.Represents w p) (b : Wire.Represents w q) : p = q :=
  Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) (a.2.trans b.2.symm))

def Reads (s : String) (q : Quality) : Prop :=
  ∃ w, Syntax s w ∧ w.Represents q

def Weight (s : String) (q : Quality) : Prop :=
  ∃ w, Grammar.Reads Grammar.weight s w ∧ w.Represents q

def Effective (supplied : Option Quality) (q : Quality) : Prop :=
  (supplied = none ∧ q = 1000) ∨ supplied = some q

def Acceptable (q : Quality) : Prop := q.val ≠ 0

def Preferred (p q : Quality) : Prop := q.val < p.val

theorem least (ok : Acceptable q) : (1 : Quality) ≤ q := by
  change 1 ≤ q.val
  exact Nat.pos_of_ne_zero ok

theorem greatest (q : Quality) : q ≤ (1000 : Quality) := Nat.le_of_lt_succ q.isLt

end Quality
end Http
