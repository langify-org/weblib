import Utf8

/-! RFC 3986 §§2.1, 2.4. Decode one ASCII component after separating its
delimiters. Which literal characters are allowed depends on the component.
Octets are interpreted as UTF-8 only where the referring standard demands it. -/
namespace Uri.Percent

/-- Hexadecimal digit value, including both cases. -/
def Hex (c : Char) (n : Nat) : Prop :=
  (n < 10 ∧ c.toNat = 48 + n) ∨
  (10 ≤ n ∧ n < 16 ∧ (c.toNat = 55 + n ∨ c.toNat = 87 + n))

/-- Only literal percent signs in the original input open an escape. -/
inductive Decodes : List Char → List UInt8 → Prop where
  | empty : Decodes [] []
  | literal : c ≠ '%' → c.toNat < 128 → Decodes cs bs →
    Decodes (c :: cs) (c.toNat.toUInt8 :: bs)
  | escape : Hex a h → Hex b l → Decodes cs bs →
    Decodes ('%' :: a :: b :: cs) ((16 * h + l).toUInt8 :: bs)

private def digit (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n - 48)
  else if 65 ≤ n ∧ n ≤ 70 then some (n - 55)
  else if 97 ≤ n ∧ n ≤ 102 then some (n - 87)
  else none

private theorem digit_iff : digit c = some n ↔ Hex c n := by
  unfold digit Hex
  dsimp
  repeat' split
  all_goals simp <;> omega

def bytes : List Char → Option (List UInt8)
  | [] => some []
  | '%' :: a :: b :: cs => do
    let h ← digit a
    let l ← digit b
    return (16 * h + l).toUInt8 :: (← bytes cs)
  | '%' :: _ => none
  | c :: cs => if c.toNat < 128 then (c.toNat.toUInt8 :: ·) <$> bytes cs else none

theorem bytes_iff : bytes cs = some bs ↔ Decodes cs bs := by
  constructor
  · intro ok
    induction cs using bytes.induct generalizing bs with
    | case1 => cases ok; exact .empty
    | case2 _ _ _ ih =>
      rw [bytes] at ok
      obtain ⟨_, a, rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_, b, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_, tail, eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      exact .escape (digit_iff.mp a) (digit_iff.mp b) (ih tail)
    | case3 => rw [bytes] at ok <;> first | assumption | contradiction
    | case4 c cs _ h small ih =>
      simp only [bytes, small, ↓reduceIte] at ok
      obtain ⟨_, tail, rfl⟩ := Option.map_eq_some_iff.mp ok
      exact .literal h small (ih tail)
    | case5 _ _ _ _ large => simp [bytes, large] at ok
  · intro d
    induction d with
    | empty => rfl
    | literal ne small _ ih => simp [bytes, ne, small, ih]
    | escape a b _ ih => simp [bytes, digit_iff.mpr a, digit_iff.mpr b, ih]

def decode (s : String) : Option String := do
  let bs ← bytes s.toList
  String.fromUTF8? bs.toByteArray

theorem decode_iff : decode s = some t ↔
    ∃ bs, Decodes s.toList bs ∧ t.toUTF8 = bs.toByteArray := by
  simp only [decode, bind, Option.bind_eq_some_iff, bytes_iff, Utf8.decode_iff]

/-- A malformed octet sequence cannot produce a replacement character. -/
theorem invalid (p : Decodes s.toList bs) (bad : ¬Utf8.Valid bs.toByteArray) :
    decode s = none := by
  simp [decode, bytes_iff.mpr p, Utf8.invalid_iff.mp bad]

private def hexChar (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 55 + n)

private theorem hexChar_spec (h : n < 16) : Hex (hexChar n) n := by
  unfold hexChar Hex
  split
  · left
    refine ⟨by omega, ?_⟩
    rw [Char.ofNat, dite_eq_left (by unfold Nat.isValidChar; omega)]
    rfl
  · refine .inr ⟨by omega, h, .inl ?_⟩
    rw [Char.ofNat, dite_eq_left (by unfold Nat.isValidChar; omega)]
    rfl

-- Preserve unreserved characters and the pointer's slash separators.
private def keep (n : Nat) : Prop :=
  (65 ≤ n ∧ n ≤ 90) ∨ (97 ≤ n ∧ n ≤ 122) ∨ (48 ≤ n ∧ n ≤ 57) ∨
  n = 45 ∨ n = 46 ∨ n = 95 ∨ n = 126 ∨ n = 47

instance (n) : Decidable (keep n) := by unfold keep; infer_instance

private def spell (b : UInt8) : List Char :=
  if keep b.toNat then [Char.ofNat b.toNat]
  else ['%', hexChar (b.toNat / 16), hexChar (b.toNat % 16)]

private theorem spelled (bs : List UInt8) : Decodes (bs.flatMap spell) bs := by
  induction bs with
  | nil => exact .empty
  | cons b bs ih =>
    rw [List.flatMap_cons, spell]
    split
    · rename_i ok
      unfold keep at ok
      have eq : (Char.ofNat b.toNat).toNat = b.toNat := by
        rw [Char.ofNat, dite_eq_left (by unfold Nat.isValidChar; omega)]
        rfl
      have ne : Char.ofNat b.toNat ≠ '%' := by
        intro h
        rw [h] at eq
        change 37 = b.toNat at eq
        omega
      have p := Decodes.literal ne (by omega) ih
      simpa only [eq, Nat.toUInt8, UInt8.ofNat_toNat, List.cons_append, List.nil_append] using p
    · have p := Decodes.escape (hexChar_spec (n := b.toNat / 16) (by have := b.toNat_lt; omega))
        (hexChar_spec (n := b.toNat % 16) (by omega)) ih
      simpa only [Nat.div_add_mod, Nat.toUInt8, UInt8.ofNat_toNat, List.cons_append, List.nil_append] using p

/-- Encode a UTF-8 fragment payload. Slash stays literal. -/
def fragment (s : String) : String :=
  String.ofList (s.toUTF8.data.toList.flatMap spell)

theorem roundtrip (s : String) : decode (fragment s) = some s := by
  apply decode_iff.mpr
  refine ⟨_, by rw [fragment, String.toList_ofList]; exact spelled _, ?_⟩
  apply ByteArray.ext
  exact Array.toList_inj.mp (by simp)

end Uri.Percent
