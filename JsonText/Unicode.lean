namespace JsonText

/-- §7. A Unicode escape carries one UTF-16 code unit, including surrogates. -/
abbrev CodeUnit := Fin 65536
abbrev Units := List CodeUnit

namespace Units

/-- The unit sequence used to compare direct and escaped spellings (§8.3). -/
def scalar (c : Char) : Units :=
  let n := c.toNat
  if h : n < 0x10000 then [⟨n, h⟩] else
    have range : Nat.isValidChar c.toNat := c.valid
    [⟨0xD800 + (n - 0x10000) / 1024, by unfold Nat.isValidChar at range; omega⟩,
     ⟨0xDC00 + (n - 0x10000) % 1024, by omega⟩]

def encode (s : String) : Units := s.toList.flatMap scalar

/-- §8.2. Conversion to Unicode scalars is partial. Never silently substitute U+FFFD. -/
def chars : Units → Option (List Char)
  | [] => some []
  | u :: rest =>
    if u.val < 0xD800 ∨ 0xDFFF < u.val then
      (Char.ofNat u.val :: ·) <$> chars rest
    else match rest with
      | [] => none
      | v :: tail =>
        if u.val < 0xDC00 ∧ 0xDC00 ≤ v.val ∧ v.val ≤ 0xDFFF then
          let n := 0x10000 + (u.val - 0xD800) * 1024 + (v.val - 0xDC00)
          (Char.ofNat n :: ·) <$> chars tail
        else none

def decode (us : Units) : Option String := String.ofList <$> chars us

theorem chars_scalar (c : Char) (us : Units) :
    chars (scalar c ++ us) = (c :: ·) <$> chars us := by
  have range : Nat.isValidChar c.toNat := c.valid
  unfold Nat.isValidChar at range
  unfold scalar
  dsimp
  split
  · simp only [List.cons_append, List.nil_append]
    rw [chars.eq_def]
    dsimp
    rw [ite_eq_left (by omega), Char.ofNat_toNat]
  · simp only [List.cons_append, List.nil_append]
    rw [chars.eq_def]
    dsimp
    rw [ite_eq_right (by omega)]
    rw [ite_eq_left (by omega)]
    rw [show 65536 + (55296 + (c.toNat - 65536) / 1024 - 55296) * 1024 +
      (56320 + (c.toNat - 65536) % 1024 - 56320) = c.toNat by omega, Char.ofNat_toNat]

@[simp] theorem decode_encode (s : String) : decode (encode s) = some s := by
  have aux (cs : List Char) : chars (cs.flatMap scalar) = some cs := by
    induction cs with
    | nil => rfl
    | cons c cs ih => rw [List.flatMap_cons, chars_scalar, ih]; rfl
  simp [decode, encode, aux]

theorem encode_injective {s t : String} : encode s = encode t ↔ s = t := by
  constructor
  · intro h
    simpa using congrArg decode h
  · exact congrArg encode

private theorem char_code (h : Nat.isValidChar n) : (Char.ofNat n).toNat = n := by
  rw [Char.ofNat, dite_eq_left h]
  rfl

private theorem single (u : CodeUnit) (h : u.val < 0xD800 ∨ 0xDFFF < u.val) :
    scalar (Char.ofNat u.val) = [u] := by
  have valid : Nat.isValidChar u.val := by unfold Nat.isValidChar; omega
  unfold scalar
  simp [char_code valid, u.isLt]

private theorem pair (u v : CodeUnit)
    (hi : 0xD800 ≤ u.val ∧ u.val < 0xDC00) (lo : 0xDC00 ≤ v.val ∧ v.val ≤ 0xDFFF) :
    scalar (Char.ofNat (0x10000 + (u.val - 0xD800) * 1024 + (v.val - 0xDC00))) = [u,v] := by
  generalize e : 0x10000 + (u.val - 0xD800) * 1024 + (v.val - 0xDC00) = n
  have valid : Nat.isValidChar n := by unfold Nat.isValidChar; omega
  unfold scalar
  dsimp only
  have := char_code valid
  split
  · omega
  · simp only [List.cons.injEq, and_true, Fin.ext_iff]; constructor <;> omega

private theorem flatMap_chars {us : Units} (h : chars us = some cs) :
    cs.flatMap scalar = us := by
  cases us with
  | nil => cases h; rfl
  | cons u rest =>
    rw [chars.eq_def] at h
    dsimp only at h
    split at h
    · rename_i ok
      obtain ⟨xs, p, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [List.flatMap_cons, single u ok, flatMap_chars p]
      rfl
    · cases rest with
      | nil => contradiction
      | cons v tail =>
        dsimp only at h
        split at h
        · obtain ⟨xs, p, rfl⟩ := Option.map_eq_some_iff.mp h
          rw [List.flatMap_cons, pair u v (by omega) (by omega), flatMap_chars p]
          rfl
        · contradiction
termination_by us.length

/-- Two distinct unit sequences never decode to the same scalar string. -/
theorem decode_iff : decode us = some s ↔ encode s = us := by
  constructor
  · intro h
    obtain ⟨cs, p, rfl⟩ := Option.map_eq_some_iff.mp h
    simpa [encode] using flatMap_chars p
  · rintro rfl; exact decode_encode s

end Units
end JsonText
