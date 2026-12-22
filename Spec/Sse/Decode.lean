import Sse.Run
import Utf8

/-! HTML §9.2.6 uses the Encoding Standard's UTF-8 decode hook.
The hook handles the BOM and uses replacement mode. In the decoder
of §8.1.1 an out-of-range continuation ends the incomplete sequence.
Read that byte again as a possible leading byte. -/
namespace Sse

/-- `more` counts the bytes needed *after* the next continuation.
Special bounds apply only to the first continuation. -/
inductive Decoder where
  | start
  | pending (more scalar low high : Nat)
  deriving Repr, DecidableEq

inductive Lead : Nat → Decoder → List Char → Prop where
  | ascii : n < 0x80 → Lead n .start [Char.ofNat n]
  | two : 0xc2 ≤ n → n ≤ 0xdf → Lead n (.pending 0 (n-0xc0) 0x80 0xbf) []
  | three : 0xe0 ≤ n → n ≤ 0xef →
      Lead n (.pending 1 (n-0xe0) (if n = 0xe0 then 0xa0 else 0x80)
        (if n = 0xed then 0x9f else 0xbf)) []
  | four : 0xf0 ≤ n → n ≤ 0xf4 →
      Lead n (.pending 2 (n-0xf0) (if n = 0xf0 then 0x90 else 0x80)
        (if n = 0xf4 then 0x8f else 0xbf)) []
  | invalid : (0x80 ≤ n ∧ n < 0xc2) ∨ 0xf4 < n → Lead n .start ['�']

inductive ReadByte : Decoder → UInt8 → Decoder → List Char → Prop where
  | first : Lead b.toNat d cs → ReadByte .start b d cs
  | retry : (b.toNat < lo ∨ hi < b.toNat) → Lead b.toNat d cs →
      ReadByte (.pending more n lo hi) b d ('�' :: cs)
  | last : lo ≤ b.toNat → b.toNat ≤ hi →
      ReadByte (.pending 0 n lo hi) b .start [Char.ofNat (n*64 + (b.toNat-128))]
  | next : lo ≤ b.toNat → b.toNat ≤ hi →
      ReadByte (.pending (more+1) n lo hi) b (.pending more (n*64 + (b.toNat-128)) 128 191) []

def Decoder.endOfInput : Decoder → List Char
  | .start => []
  | .pending .. => ['�']

def stripBom : List Char → List Char
  | '\uFEFF' :: tail => tail
  | chars => chars

/-- Decode all bytes, flush a truncated sequence, strip at most one BOM. -/
def Decodes (bytes : ByteArray) (out : List Char) : Prop :=
  ∃ d cs, Runs ReadByte .start bytes.data.toList d cs ∧
    out = stripBom (cs ++ d.endOfInput)

private theorem finishChar {n : Nat} (h : ReadByte d b .start [Char.ofNat n])
    (eq : n = c.toNat) : Runs ReadByte d [b] .start [c] := by
  rw [eq,Char.ofNat_toNat] at h
  exact .cons (xs := [c]) (ys := []) h .nil

private theorem moreBytes (h : ReadByte d b e []) (rest : Runs ReadByte e bs .start [c]) :
    Runs ReadByte d (b :: bs) .start [c] := .cons (xs := []) h rest

/-- The replacement decoder agrees with the strict RFC 3629 model on
the entire encoding of every Unicode scalar, including the special
second-byte boundaries around surrogates and overlong encodings. -/
theorem read_scalar (c : Char) :
    Runs ReadByte .start (String.utf8EncodeChar c) .start [c] := by
  have bounds : Nat.isValidChar c.toNat := c.valid
  unfold Nat.isValidChar at bounds
  rw [String.utf8EncodeChar]
  dsimp
  (repeat' split) <;> first
  | refine finishChar (.first (.ascii ?_)) ?_
  | refine moreBytes (.first (.two ?_ ?_)) (finishChar (.last ?_ ?_) ?_)
  | refine moreBytes (.first (.three ?_ ?_))
      (moreBytes (.next ?_ ?_) (finishChar (.last ?_ ?_) ?_))
  | refine moreBytes (.first (.four ?_ ?_)) (moreBytes (.next ?_ ?_)
      (moreBytes (.next ?_ ?_) (finishChar (.last ?_ ?_) ?_)))
  all_goals simp only [UInt8.toNat_ofNat']
  all_goals first | omega | split <;> omega

theorem read_encoded (cs : List Char) :
    Runs ReadByte .start cs.utf8Encode.data.toList .start cs := by
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    rw [List.utf8Encode_cons,ByteArray.data_append,Array.toList_append]
    simpa [List.utf8Encode] using (read_scalar c).append ih

theorem decodes_utf8 (s : String) : Decodes s.toUTF8 (stripBom s.toList) := by
  refine ⟨.start,s.toList,?_,by simp [Decoder.endOfInput]⟩
  rw [String.toUTF8_eq_toByteArray, ← String.ofList_toList (s := s), String.toByteArray_ofList,
    String.toList_ofList]
  exact read_encoded _

end Sse
