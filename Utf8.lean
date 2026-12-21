import Utf8.Grammar

/-! Equivalence of RFC 3629 §§3–4 with Lean's own UTF-8 model. -/
namespace Utf8
open Abnf

/-- Octets of one Unicode scalar in the Lean model. -/
noncomputable def octets (c : Char) : List Nat :=
  (String.utf8EncodeChar c).map UInt8.toNat

private theorem encoded (c : Char) : Unit (octets c) := by
  have bounds : Nat.isValidChar c.toNat := c.valid
  unfold Nat.isValidChar at bounds
  rw [unit_iff, octets, String.utf8EncodeChar]
  dsimp
  split
  · exact .inl ⟨_, by simp only [UInt8.toNat_ofNat']; omega, rfl⟩
  split
  · refine .inr (.inl ⟨_, _, ?_, ?_, ?_, ?_, rfl⟩)
    all_goals simp only [UInt8.toNat_ofNat']; omega
  split
  · refine .inr (.inr (.inl ⟨_, _, _, rfl, ?_⟩))
    simp only [UInt8.toNat_ofNat']
    omega
  · refine .inr (.inr (.inr ⟨_, _, _, _, rfl, ?_⟩))
    simp only [UInt8.toNat_ofNat']
    omega

private theorem code (h : n.isValidChar) : (Char.ofNatAux n h).val.toNat = n := rfl

theorem character (xs : List Nat) : Unit xs ↔ ∃ c, octets c = xs := by
  constructor
  · rw [unit_iff]
    rintro (⟨a, _, rfl⟩ | ⟨a, b, _, _, _, _, rfl⟩ | ⟨a, b, c, rfl, h⟩ | ⟨a, b, c, d, rfl, h⟩)
    case' inl => refine ⟨Char.ofNatAux a (by unfold Nat.isValidChar; omega), ?_⟩
    case' inr.inl => refine ⟨Char.ofNatAux ((a-192)*64 + (b-128)) (by unfold Nat.isValidChar; omega), ?_⟩
    case' inr.inr.inl =>
      refine ⟨Char.ofNatAux ((a-224)*4096 + (b-128)*64 + (c-128)) (by unfold Nat.isValidChar; omega), ?_⟩
    case' inr.inr.inr =>
      refine ⟨Char.ofNatAux ((a-240)*262144 + (b-128)*4096 + (c-128)*64 + (d-128))
        (by unfold Nat.isValidChar; omega), ?_⟩
    all_goals
      simp only [octets, String.utf8EncodeChar, code]
      repeat' split
      all_goals simp only [List.map_cons, List.map_nil, List.cons.injEq, UInt8.toNat_ofNat', and_true, eq_self] <;> omega
  · rintro ⟨c, rfl⟩
    exact encoded c

/-- No decoding assumptions. Every grammatical sequence is the encoding
of a list of Unicode scalars, and every such encoding is grammatical. -/
theorem valid_iff (bytes : ByteArray) : Valid bytes ↔ bytes.IsValidUTF8 := by
  change Derives grammar (.ref "utf8-octets") (bytes.data.toList.map UInt8.toNat) ↔ _
  have unit (bs : List UInt8) : Unit (bs.map UInt8.toNat) ↔ ∃ c, String.utf8EncodeChar c = bs := by
    rw [character]
    simp only [octets, List.map_inj_right (fun _ _ => UInt8.toNat_inj.mp)]
  rw [Derives.ref_iff (e := .rep 0 none (.ref "utf8-char")) (by rfl),
    Derives.star_map_iff UInt8.toNat String.utf8EncodeChar unit]
  obtain ⟨⟨bs⟩⟩ := bytes
  constructor
  · rintro ⟨cs, eq⟩
    exact .intro cs (congrArg (fun xs => ByteArray.mk (Array.mk xs)) eq.symm)
  · rintro ⟨cs, h⟩
    rw [List.utf8Encode, ByteArray.mk.injEq, Array.mk.injEq] at h
    exact ⟨cs, h.symm⟩

theorem validate_iff (bytes : ByteArray) : bytes.validateUTF8 = true ↔ Valid bytes :=
  ByteArray.validateUTF8_eq_true_iff.trans (valid_iff bytes).symm

theorem decode_iff : String.fromUTF8? bytes = some s ↔ s.toUTF8 = bytes := by
  constructor
  · unfold String.fromUTF8?
    split
    · intro h
      cases h
      rfl
    · simp
  · rintro rfl
    rw [String.toUTF8_eq_toByteArray, String.fromUTF8?, dite_eq_left s.isValidUTF8]
    rfl

theorem valid_iff_encodes (bytes : ByteArray) : Valid bytes ↔ ∃ s : String, s.toUTF8 = bytes := by
  rw [valid_iff]
  constructor
  · rintro ⟨cs, rfl⟩
    exact ⟨String.ofList cs, String.toByteArray_ofList⟩
  · rintro ⟨s, rfl⟩
    exact s.isValidUTF8

theorem invalid_iff : ¬Valid bytes ↔ String.fromUTF8? bytes = none := by
  simp only [valid_iff_encodes, ← decode_iff, ← Option.isSome_iff_exists]
  simp

end Utf8
