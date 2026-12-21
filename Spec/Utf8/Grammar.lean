import Abnf.Notation

/-! RFC 3629 §4. Terminals are octets. Group the first two octets of
long encodings to expose the restrictions on the second octet. -/
namespace Utf8
open Abnf

def grammar : Grammar := abnf% r#"
  UTF8-octets = *UTF8-char
  UTF8-char   = %x00-7F / %xC2-DF tail / start3 tail / start4 tail tail
  tail        = %x80-BF
  start3      = %xE0 %xA0-BF / %xE1-EC tail / %xED %x80-9F / %xEE-EF tail
  start4      = %xF0 %x90-BF / %xF1-F3 tail / %xF4 %x80-8F
"#

def Valid (bytes : ByteArray) : Prop :=
  Accepts grammar "UTF8-octets" (bytes.data.toList.map UInt8.toNat)

def Unit (xs : List Nat) : Prop := Derives grammar (.ref "utf8-char") xs

private def Yields (g : Grammar) (e : Expr) (p : List Nat → Prop) :=
  ∃ w, Derives g e w ∧ p w

private theorem alt :
    Yields g (.alt a b) p ↔ Yields g a p ∨ Yields g b p := by
  simp only [Yields, Derives.alt_iff, or_and_right, exists_or]

private theorem seq :
    Yields g (.seq a b) p ↔ Yields g a fun x => Yields g b fun y => p (x ++ y) := by
  constructor
  · rintro ⟨_, h, q⟩
    obtain ⟨x, y, l, r, rfl⟩ := Derives.seq_iff.mp h
    exact ⟨_, l, _, r, q⟩
  · rintro ⟨_, a, _, b, h⟩
    exact ⟨_, .seq a b, h⟩

private theorem range :
    Yields g (.range l h) p ↔ ∃ n, l ≤ n ∧ n ≤ h ∧ p [n] := by
  constructor
  · rintro ⟨_, d, q⟩
    cases d with | range a b => exact ⟨_, a, b, q⟩
  · rintro ⟨_, a, b, q⟩
    exact ⟨_, .range a b, q⟩

private theorem named :
    Yields g (.ref key) p ↔ ∃ e, g.lookup key = some e ∧ Yields g e p := by
  constructor
  · rintro ⟨_, h, q⟩
    cases h with | ref h r => exact ⟨_, h, _, r, q⟩
  · rintro ⟨_, h, _, r, q⟩
    exact ⟨_, .ref h r, q⟩

theorem unit_iff (xs : List Nat) : Unit xs ↔
    (∃ a, a ≤ 127 ∧ xs = [a]) ∨
    (∃ a b, 194 ≤ a ∧ a ≤ 223 ∧ 128 ≤ b ∧ b ≤ 191 ∧ xs = [a,b]) ∨
    (∃ a b c, xs = [a,b,c] ∧ 224 ≤ a ∧ a ≤ 239 ∧ 128 ≤ b ∧ b ≤ 191 ∧
      (a = 224 → 160 ≤ b) ∧ (a = 237 → b ≤ 159) ∧ 128 ≤ c ∧ c ≤ 191) ∨
    (∃ a b c d, xs = [a,b,c,d] ∧ 240 ≤ a ∧ a ≤ 244 ∧ 128 ≤ b ∧ b ≤ 191 ∧
      (a = 240 → 144 ≤ b) ∧ (a = 244 → b ≤ 143) ∧
      128 ≤ c ∧ c ≤ 191 ∧ 128 ≤ d ∧ d ≤ 191) := by
  rw [show Unit xs ↔ Yields grammar (.ref "utf8-char") (xs = ·) by simp [Yields, Unit]]
  simp +decide [grammar, named, List.lookup, seq, range, alt, or_assoc, ← exists_and_left]
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  rw [← or_assoc, ← or_assoc, ← or_assoc]
  apply or_congr <;> simp only [← exists_or] <;> repeat' apply exists_congr; intro
  all_goals grind
end Utf8
