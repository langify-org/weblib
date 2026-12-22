import Init.Data.Rat
import Abnf.Decimal

namespace JsonText

/-- §6. A signed coefficient times a power of ten. Keep the exponent symbolic.
The sign of zero is still available to the receiver. -/
structure Number where
  negative : Bool
  coefficient : Nat
  exponent : Int
  deriving DecidableEq, Repr

namespace Number

/-- One choice of interpretation, without rounding or a fixed precision. -/
def exactValue (n : Number) : Rat :=
  let m : Rat := if n.negative then -(n.coefficient : Rat) else n.coefficient
  match n.exponent with
  | .ofNat e => m * 10 ^ e
  | .negSucc e => m / 10 ^ (e + 1)

/-- Another exact representation uses an integer and a nonnegative scale. -/
def scaled (n : Number) : Int × Nat :=
  let m : Int := if n.negative then -(n.coefficient : Int) else n.coefficient
  match n.exponent with
  | .ofNat e => (m * 10 ^ e, 0)
  | .negSucc e => (m, e + 1)

theorem scaled_exact (n : Number) :
    (n.scaled.1 : Rat) / 10 ^ n.scaled.2 = n.exactValue := by
  rcases n with ⟨_ | _, c, e | e⟩ <;>
    simp [scaled, exactValue, Rat.intCast_mul, Rat.intCast_pow,
      Rat.intCast_natCast, Rat.intCast_neg, Rat.div_def, show (1 : Rat)⁻¹ = 1 by decide +kernel]

def ofScaled (m : Int) (k : Nat) : Number :=
  ⟨decide (m < 0), m.natAbs, -(k : Int)⟩

@[simp] theorem scaled_ofScaled (m : Int) (k : Nat) : (ofScaled m k).scaled = (m, k) := by
  have sign : (if m < 0 then -(m.natAbs : Int) else m.natAbs) = m := by split <;> omega
  cases k with
  | zero => simp [scaled, ofScaled, sign]
  | succ k =>
    have neg : -((k : Int) + 1) = Int.negSucc k := by omega
    simp [scaled, ofScaled, neg, sign]

/-- Exact interpretation reaches precisely the rationals with a finite decimal expansion. -/
theorem exactValue_iff (q : Rat) :
    (∃ n : Number, n.exactValue = q) ↔ ∃ m : Int, ∃ k : Nat, (m : Rat) / 10 ^ k = q := by
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨_, _, scaled_exact n⟩
  · rintro ⟨m, k, rfl⟩
    exact ⟨ofScaled m k, by rw [← scaled_exact, scaled_ofScaled]⟩

/-- Positional value of ASCII decimal digits. Syntax is checked separately. -/
def decimal (digits : List Char) : Nat :=
  Abnf.Decimal.value digits

private def digits (cs : List Char) : Option (List Char × List Char) :=
  let ds := cs.takeWhile Char.isDigit
  if ds.isEmpty then none else some (ds, cs.dropWhile Char.isDigit)

private def integer : List Char → Option (List Char × List Char)
  | '0' :: rest => some (['0'], rest)
  | cs => digits cs

private def fraction : List Char → Option (List Char × List Char)
  | '.' :: rest => digits rest
  | cs => some ([], cs)

private def exp : List Char → Option (Int × List Char)
  | 'e' :: cs | 'E' :: cs => do
    let (neg, ds) := match cs with
      | '-' :: rest => (true, rest)
      | '+' :: rest => (false, rest)
      | rest => (false, rest)
    let (es, rest) ← digits ds
    let e : Int := decimal es
    return (if neg then -e else e, rest)
  | cs => some (0, cs)

/-- Read one number. A leading zero ends the integer part. The enclosing
production must consume the remainder, so e.g. `01` cannot be a JSON text. -/
def read (cs : List Char) : Option (Number × List Char) := do
  let (neg, body) := match cs with
    | '-' :: rest => (true, rest)
    | rest => (false, rest)
  let (whole, rest) ← integer body
  let (frac, rest) ← fraction rest
  let (e, rest) ← exp rest
  return (⟨neg, decimal (whole ++ frac), e - frac.length⟩, rest)

private theorem digits_lt (h : digits cs = some (ds, rest)) : rest.length < cs.length := by
  simp only [digits] at h
  split at h
  · contradiction
  · cases h
    rename_i ne
    have lengths := congrArg List.length (List.takeWhile_append_dropWhile
      (l := cs) (p := Char.isDigit))
    rw [List.length_append] at lengths
    simp at ne
    have := List.length_pos_iff.mpr ne
    omega

private theorem integer_lt (h : integer cs = some (ds, rest)) : rest.length < cs.length := by
  unfold integer at h
  split at h
  · cases h; simp
  · exact digits_lt h

private theorem fraction_le (h : fraction cs = some (ds, rest)) : rest.length ≤ cs.length := by
  unfold fraction at h
  split at h
  · have := digits_lt h; simp; omega
  · cases h; exact Nat.le_refl _

private theorem exp_le (h : exp cs = some (e, rest)) : rest.length ≤ cs.length := by
  unfold exp at h
  split at h
  all_goals try cases h; exact Nat.le_refl _
  all_goals
    obtain ⟨⟨_, _⟩, d, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have := digits_lt d
    split at this <;> simp at this ⊢ <;> omega

theorem progress (h : read cs = some (n, rest)) : rest.length < cs.length := by
  unfold read at h
  dsimp only at h
  split at h
  all_goals
    obtain ⟨⟨_, _⟩, i, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_, _⟩, f, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_, _⟩, e, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have := integer_lt i
    have := fraction_le f
    have := exp_le e
    simp_all only [List.length_cons]
    omega

private theorem digit (n : Nat) :
    ∃ c : Char, c.isDigit ∧ c.toNat - '0'.toNat = n % 10 := by
  have ten : ∀ d : Fin 10, (Char.ofNat (48 + d.val)).isDigit ∧
      (Char.ofNat (48 + d.val)).toNat - '0'.toNat = d.val := by decide
  exact ⟨_, ten ⟨n % 10, by omega⟩⟩

private theorem numerals (n : Nat) :
    ∃ ds, decimal ds = n ∧ ds ≠ [] ∧ ∀ c ∈ ds, c.isDigit := by
  obtain ⟨c, ok, val⟩ := digit n
  by_cases h : n < 10
  · exact ⟨[c], by simpa [decimal, Abnf.Decimal.value] using val.trans (Nat.mod_eq_of_lt h), by simp, by simp [ok]⟩
  obtain ⟨ds, num, _, allDigits⟩ := numerals (n / 10)
  refine ⟨ds ++ [c], ?_, by simp, by simp only [List.mem_append, List.mem_singleton]; grind⟩
  unfold decimal Abnf.Decimal.value at *
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, num, val]
  omega
termination_by n

private theorem digits_append (nonempty : ds ≠ []) (allDigits : ∀ c ∈ ds, Char.isDigit c)
    (stop : ¬ Char.isDigit x) :
    digits (ds ++ x :: cs) = some (ds, x :: cs) := by
  simp [digits, List.takeWhile_append_of_pos allDigits, List.dropWhile_append_of_pos allDigits,
    List.takeWhile_cons_of_neg stop, List.dropWhile_cons_of_neg stop, nonempty]

private theorem write_exp (e : Int) :
    ∃ cs, ∀ rest, exp ('e' :: (cs ++ ' ' :: rest)) = some (e, ' ' :: rest) := by
  obtain ⟨ds, value, ne, allDigits⟩ := numerals e.natAbs
  refine ⟨(if e < 0 then '-' else '+') :: ds, fun rest => ?_⟩
  have h := digits_append (cs := rest) ne allDigits (show ¬ Char.isDigit ' ' by decide)
  split <;> simp [exp, h, value] <;> omega

/-- Every coefficient and exponent can be written. Use 0.<digits> and
compensate in the exponent, so leading zero restrictions never interfere. -/
theorem writable (n : Number) :
    ∃ cs, ∀ rest, read ((if n.negative then '-' :: '0' :: cs else '0' :: cs) ++ ' ' :: rest) =
      some (n, ' ' :: rest) := by
  rcases n with ⟨neg, m, e⟩
  obtain ⟨ds, value, ne, allDigits⟩ := numerals m
  obtain ⟨es, exponent⟩ := write_exp (e + ds.length)
  refine ⟨'.' :: (ds ++ 'e' :: es), fun rest => ?_⟩
  have frac := digits_append (cs := es ++ ' ' :: rest) ne allDigits
    (show ¬ Char.isDigit 'e' by decide)
  have coeff : decimal ('0' :: ds) = m := value
  cases neg <;> simp [read, integer, fraction, frac, exponent, coeff]

end Number
end JsonText
