import Sse.Decode
import SseDecide.Run

namespace Sse

def lead (n : Nat) : Decoder × List Char :=
  if n < 0x80 then (.start,[Char.ofNat n])
  else if n < 0xc2 || n > 0xf4 then (.start,['�'])
  else if n < 0xe0 then (.pending 0 (n-0xc0) 128 191, [])
  else if n < 0xf0 then (.pending 1 (n-0xe0)
      (if n = 0xe0 then 160 else 128) (if n = 0xed then 159 else 191), [])
  else (.pending 2 (n-0xf0)
      (if n = 0xf0 then 144 else 128) (if n = 0xf4 then 143 else 191), [])

theorem lead_iff : lead n = (d,cs) ↔ Lead n d cs := by
  constructor
  · intro h
    unfold lead at h
    split at h
    · cases h; exact .ascii (by assumption)
    split at h
    · cases h; exact .invalid (by simp_all)
    split at h
    · cases h; exact .two (by simp_all) (by omega)
    split at h
    · cases h; exact .three (by omega) (by omega)
    · cases h; exact .four (by omega) (by simp_all)
  · intro h
    cases h <;> unfold lead <;> simp only [Bool.or_eq_true,decide_eq_true_eq]
    all_goals repeat' first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]
    all_goals rfl

def readByte : Step Decoder UInt8 Char
  | .start, b => lead b.toNat
  | .pending more n low high, b =>
    if low ≤ b.toNat ∧ b.toNat ≤ high then
      let point := n * 64 + (b.toNat-128)
      match more with
      | 0 => (.start,[Char.ofNat point])
      | k+1 => (.pending k point 128 191,[])
    else
      let (next,cs) := lead b.toNat
      (next,'�' :: cs)

theorem readByte_iff : readByte s b = (t,cs) ↔ ReadByte s b t cs := by
  constructor
  · intro h
    cases s with
    | start => exact .first (lead_iff.mp h)
    | pending more n lo hi =>
      simp only [readByte] at h
      split at h
      · rename_i ok
        cases more <;> cases h
        · exact .last ok.1 ok.2
        · exact .next ok.1 ok.2
      · cases h
        exact .retry (by omega) (lead_iff.mp (Prod.eta _).symm)
  · intro h
    cases h with
    | first p => exact lead_iff.mpr p
    | retry bad p =>
      simp only [readByte,lead_iff.mpr p]
      rw [ite_eq_right (by omega)]
    | last lo hi => simp [readByte,lo,hi]
    | next lo hi => simp [readByte,lo,hi]

def decode (bytes : ByteArray) : List Char :=
  let (d,cs) := drive readByte .start bytes.data.toList
  stripBom (cs ++ d.endOfInput)

theorem decode_iff : decode bytes = cs ↔ Decodes bytes cs := by
  unfold decode Decodes
  simp only [← drive_iff readByte_iff]
  generalize drive readByte .start bytes.data.toList = result
  obtain ⟨d,out⟩ := result
  simp [and_assoc,eq_comm]

theorem decode_text (s : String) : decode s.toUTF8 = stripBom s.toList :=
  decode_iff.mpr (decodes_utf8 s)

theorem decode_valid (h : Utf8.Valid bytes) :
    ∃ s : String, s.toUTF8 = bytes ∧ decode bytes = stripBom s.toList := by
  obtain ⟨s,rfl⟩ := (Utf8.valid_iff_encodes _).mp h
  exact ⟨s,rfl,decode_text s⟩

end Sse
