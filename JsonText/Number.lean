import Init.Data.Rat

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

private def decimal (digits : List Char) : Nat :=
  digits.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0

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

end Number
end JsonText
