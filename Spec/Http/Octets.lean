import Http.Grammar

/-!
# Deriving octet languages from the ABNF
RFC 9110 §§2.1, 5.1, 5.5–5.6.3. Concatenation and repetition split a
word back into octets. Character classes have exactly one octet per
occurrence. This permits linear tests even for ambiguous repetitions.
-/

namespace Http
open Abnf

@[simp] theorem foldCase_idempotent (xs : Octets) : foldCase (foldCase xs) = foldCase xs := by
  have h : ∀ b : UInt8, b.toAsciiLower.toAsciiLower = b.toAsciiLower := by decide +kernel
  simp [foldCase, Function.comp_def, h]

@[simp] theorem foldCase_append (xs ys : Octets) :
    foldCase (xs ++ ys) = foldCase xs ++ foldCase ys := List.map_append

/-- Extensional equality of ASCII case-insensitive identifiers. -/
def SameName (a b : Octets) : Prop := foldCase a = foldCase b

instance (a b : Octets) : Decidable (SameName a b) :=
  inferInstanceAs (Decidable (foldCase a = foldCase b))

namespace Matches

theorem rule (name : String) (e : Expr) (found : grammar.lookup name = some e := by rfl) :
    Matches (.ref name) xs ↔ Matches e xs := Derives.ref_iff found

theorem alt_iff : Matches (.alt a b) xs ↔ Matches a xs ∨ Matches b xs :=
  Derives.alt_iff

theorem seq_iff : Matches (.seq a b) xs ↔
    ∃ u v, Matches a u ∧ Matches b v ∧ xs = u ++ v := by
  simp only [Matches, Derives.seq_map_iff, eq_comm (a := xs)]

theorem rep_iff : Matches (.rep lo hi e) xs ↔
    ∃ parts : List Octets, lo ≤ parts.length ∧ (∀ n, hi = some n → parts.length ≤ n) ∧
      (∀ x ∈ parts, Matches e x) ∧ xs = parts.flatten :=
  Derives.rep_map_iff UInt8.toNat

theorem star_iff : Matches (.rep 0 none e) xs ↔
    ∃ parts : List Octets, (∀ x ∈ parts, Matches e x) ∧ xs = parts.flatten := by
  simp [rep_iff]

theorem opt_iff : Matches (.rep 0 (some 1) e) xs ↔ xs = [] ∨ Matches e xs := by
  rw [rep_iff]
  constructor
  · rintro ⟨_ | ⟨x, _ | ⟨y, ys⟩⟩, _, bound, each, rfl⟩
    · exact .inl rfl
    · exact .inr (by simpa using each x List.mem_cons_self)
    · have := bound 1 rfl
      simp at this
  · rintro (rfl | h)
    · exact ⟨[], by simp⟩
    · exact ⟨[xs], by simp [h]⟩

/-- A production with a one-octet alphabet has no other readings. -/
def Symbol (e : Expr) (p : UInt8 → Bool) : Prop :=
  ∀ xs, Matches e xs ↔ ∃ b, xs = [b] ∧ p b

namespace Symbol

theorem range (lo hi : Nat) :
    Symbol (.range lo hi) (fun b => lo ≤ b.toNat && b.toNat ≤ hi) := by
  intro xs
  rcases xs with _ | ⟨b, _ | ⟨c, cs⟩⟩ <;> simp [Matches, Derives.range_iff]

theorem alt (ha : Symbol a p) (hb : Symbol b q) :
    Symbol (.alt a b) (fun x => p x || q x) := by
  intro xs
  simp only [alt_iff, ha xs, hb xs, Bool.or_eq_true, and_or_left, exists_or]

theorem ref (h : Symbol e p) (name : String) (found : grammar.lookup name = some e := by rfl) :
    Symbol (.ref name) p := fun _ => (rule name e found).trans (h _)

theorem congr (h : Symbol e p) (q : UInt8 → Bool) (eq : ∀ b, p b = q b) : Symbol e q :=
  funext eq ▸ h

theorem many (h : Symbol e p) : Matches (.rep lo none e) xs ↔
    lo ≤ xs.length ∧ ∀ b ∈ xs, p b := by
  have one (w) : Derives grammar e (List.map UInt8.toNat w) ↔ ∃ a, p a ∧ w = [a] := by
    simpa only [Matches, and_comm] using h w
  rw [Matches, Derives.repeats_iff UInt8.toNat one]
  simp only [Repeats.spells (fun a => [a]) (fun b => p b)]
  simp

end Symbol

theorem literal (c : UInt8) :
    Matches (.range c.toNat c.toNat) xs ↔ xs = [c] := by
  rw [Symbol.range _ _ _]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨b, rfl, le, ge⟩
    rw [UInt8.toNat_inj.mp (Nat.le_antisymm le ge)]
  · rintro rfl
    exact ⟨c, rfl, Nat.le_refl _, Nat.le_refl _⟩

end Matches

/-- Lift an element interpretation through *bounded* ABNF repetition.
Even for a nullable element, the bounds count readings, not bytes. -/
theorem Matches.repetition_iff {p : Octets → α → Prop}
    (one : ∀ w, Matches e w ↔ ∃ a, p w a) :
    Matches (.rep lo hi e) s ↔ ∃ xs, lo ≤ xs.length ∧
      (∀ n, hi = some n → xs.length ≤ n) ∧ Repeats p s xs :=
  Derives.repeats_iff UInt8.toNat one

theorem Matches.repeats_iff {p : Octets → α → Prop}
    (one : ∀ w, Matches e w ↔ ∃ a, p w a) :
    Matches (.rep 0 none e) s ↔ ∃ xs, Repeats p s xs := by
  simp [repetition_iff one]

end Http
