import Uri.Percent
import Uri.Layout

/-! RFC 3986 §§2, 6.2.2. Preserve the distinction between a literal
delimiter and its escaped data octet. Character-set decisions belong
to the component's producer and consumer. -/
namespace Uri.Percent

def UpperHex (c : Char) (n : Nat) : Prop :=
  (n < 10 ∧ c.toNat = 48 + n) ∨ (10 ≤ n ∧ n < 16 ∧ c.toNat = 55 + n)

theorem upper_hex (h : n < 16) : UpperHex (hexChar n) n := by
  unfold UpperHex hexChar
  split <;> rw [Char.ofNat, dite_eq_left (by unfold Nat.isValidChar; omega)]
  · exact Or.inl ⟨by omega,rfl⟩
  · exact Or.inr ⟨by omega,h,rfl⟩

/-- Component data with no reserved character licensed as a delimiter.
The producer leaves precisely the unreserved octets in plain text. -/
inductive Data : List UInt8 → List Char → Prop where
  | empty : Data [] []
  | plain : Unreserved b.toNat → Data bs cs → Data (b :: bs) (Char.ofNat b.toNat :: cs)
  | encoded : ¬ Unreserved b.toNat → UpperHex h (b.toNat / 16) → UpperHex l (b.toNat % 16) →
      Data bs cs → Data (b :: bs) ('%' :: h :: l :: cs)

theorem data_spelling (bs : List UInt8) : Data bs (bs.flatMap (spellByte false)) := by
  induction bs with
  | nil => exact .empty
  | cons b bs ih =>
    simp only [List.flatMap_cons, spellByte, Bool.false_eq_true, false_and, or_false]
    split
    · exact .plain (by assumption) ih
    · exact .encoded (by assumption) (upper_hex (by have := b.toNat_lt; omega))
        (upper_hex (by omega)) ih

def Encodes (bytes : List UInt8) (s : String) := Data bytes s.toList ∧ Decodes s.toList bytes

def Transcodes (toBytes : String → List UInt8) (source output : String) :=
  Encodes (toBytes source) output

/-- Host case folding applies to literal letters, including newly
unescaped letters. It must never lowercase the hex digits of a triplet. -/
def Unit.normal (foldCase : Bool) : Unit → List Char
  | .plain c => [if foldCase then c.toLower else c]
  | .escaped b =>
    if foldCase && decide (Unreserved b.toNat) then [(Char.ofNat b.toNat).toLower]
    else spellByte false b

def Rewrites (foldCase : Bool) (s t : String) : Prop :=
  ∃ parts, Units s.toList parts ∧ t = String.ofList (parts.flatMap (Unit.normal foldCase))

theorem Decodes.append (p : Decodes s xs) (q : Decodes t ys) :
    Decodes (s ++ t) (xs ++ ys) := by
  induction p with
  | empty => exact q
  | literal ne small _ ih => exact .literal ne small ih
  | escape a b _ ih => exact .escape a b ih

theorem Units.normal_octets (p : Units cs parts) :
    Decodes (parts.flatMap (Unit.normal false)) (parts.map Unit.byte) := by
  induction p with
  | empty => exact .empty
  | literal ne small _ ih => exact .literal ne small ih
  | @escape a h b l cs rest ha hb tail ih =>
    let v := (16 * h + l).toUInt8
    have one : Decodes (spellByte false v) [v] := by simpa using spelled false [v]
    exact one.append ih

/-- Syntax normalization outside case-insensitive fields preserves
the single-pass decoding, even for %25 followed by two more digits. -/
theorem Rewrites.same_bytes (p : Rewrites false s t) : bytes s.toList = bytes t.toList := by
  obtain ⟨_,parts,rfl⟩ := p
  rw [String.toList_ofList, bytes_iff.mpr parts.decode, bytes_iff.mpr parts.normal_octets]

/-- Finite link to the ABNF definition used for validating references. -/
theorem unreserved_iff (b : UInt8) :
    Unreserved b.toNat ↔ Abnf.Accepts grammar "unreserved" [b.toNat] := by
  let cert : Abnf.Covered grammar "unreserved" 64 := by decide +kernel
  have table : ∀ n : Fin 256, Unreserved n.val ↔
      Abnf.check grammar "unreserved" 64 cert [n.val] = true := by decide +kernel +revert
  exact (table b.toFin).trans Abnf.check_iff

end Uri.Percent
