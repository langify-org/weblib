import Abnf.Source.Syntax

/-! The case choice is made independently at each position. Numeric
sequences always match the exact terminal numbers, including non-ASCII. -/
namespace Abnf.Source

def SameLetter (sensitive : Bool) (c : Char) (n : Nat) : Prop :=
  if sensitive || !c.isAlpha then n = c.toNat
  else n = c.toUpper.toNat ∨ n = c.toLower.toNat

inductive Spells (sensitive : Bool) : Text → Word → Prop where
  | nil : Spells sensitive [] []
  | cons : SameLetter sensitive c n → Spells sensitive cs ns →
      Spells sensitive (c :: cs) (n :: ns)

theorem terminal_iff : Derives g (terminal n) xs ↔ xs = [n] := by
  rw [terminal, Derives.range_iff]
  constructor
  · rintro ⟨m, rfl, l, h⟩
    rw [Nat.le_antisymm h l]
  · rintro rfl
    exact ⟨_, rfl, Nat.le_refl _, Nat.le_refl _⟩

theorem letter_iff : Derives g (letter sensitive c) xs ↔
    ∃ n, xs = [n] ∧ SameLetter sensitive c n := by
  unfold letter SameLetter
  split
  · simp [terminal_iff]
  · simp [Derives.alt_iff, terminal_iff, and_or_left, exists_or]

theorem chain_cons : Derives g (chain (e :: es)) xs ↔
    ∃ u v, Derives g e u ∧ Derives g (chain es) v ∧ u ++ v = xs := by
  cases es with
  | nil =>
    constructor
    · intro h
      exact ⟨xs, [], h, .empty, List.append_nil _⟩
    · rintro ⟨u,v,h,hv,rfl⟩
      cases hv
      simpa [chain] using h
  | cons => exact Derives.seq_iff

theorem literal_iff : Derives g (literal sensitive cs) xs ↔ Spells sensitive cs xs := by
  induction cs generalizing xs with
  | nil =>
    constructor
    · intro h; cases h; exact .nil
    · intro h; cases h; exact .empty
  | cons c cs ih =>
    simp only [literal, List.map_cons, chain_cons]
    constructor
    · rintro ⟨_, _, h, ht, rfl⟩
      obtain ⟨_, rfl, hn⟩ := letter_iff.mp h
      exact .cons hn (ih.mp ht)
    · intro h
      cases h with
      | cons hn ht => exact ⟨_, _, letter_iff.mpr ⟨_, rfl, hn⟩, ih.mpr ht, rfl⟩

theorem exact_iff : Derives g (literal true cs) xs ↔ xs = cs.map Char.toNat := by
  rw [literal_iff]
  induction cs generalizing xs with
  | nil =>
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .nil
  | cons c cs ih =>
    constructor
    · intro h
      cases h with
      | cons hn ht => rw [ih.mp ht, show _ = c.toNat from hn]; rfl
    · rintro rfl
      exact .cons rfl (ih.mpr rfl)

theorem numbers_iff : Derives g (chain (ns.map terminal)) xs ↔ xs = ns := by
  induction ns generalizing xs with
  | nil =>
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .empty
  | cons n ns ih =>
    simp [chain_cons, terminal_iff, ih, eq_comm]

end Abnf.Source
