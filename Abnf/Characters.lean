import Abnf

/-! Lift words to Unicode scalar strings when the enclosing standard uses
characters as terminals. This choice would be wrong for a byte grammar. -/
namespace Abnf

def Matches (g : Grammar) (e : Expr) (xs : List Char) : Prop :=
  Derives g e (xs.map Char.toNat)

namespace Matches

theorem seq_iff :
    Matches g (.seq a b) xs ↔
      ∃ u v, Matches g a u ∧ Matches g b v ∧ u ++ v = xs := by
  unfold Matches
  rw [Derives.seq_iff]
  constructor
  · rintro ⟨_, _, p, q, eq⟩
    obtain ⟨u, v, rfl, rfl, rfl⟩ := List.append_eq_map_iff.mp eq
    exact ⟨u, v, p, q, rfl⟩
  · rintro ⟨u, v, p, q, rfl⟩
    exact ⟨_, _, p, q, List.map_append.symm⟩

theorem range_iff :
    Matches g (.range lo hi) xs ↔ ∃ c, xs = [c] ∧ lo ≤ c.toNat ∧ c.toNat ≤ hi := by
  rw [Matches, Derives.range_iff]
  constructor
  · rintro ⟨_, eq, p, q⟩
    obtain ⟨c, rfl, rfl⟩ := List.map_eq_singleton_iff.mp eq
    exact ⟨_, rfl, p, q⟩
  · rintro ⟨_, rfl, p, q⟩
    exact ⟨_, rfl, p, q⟩

theorem char_iff (c : Char) :
    Matches g (.range c.toNat c.toNat) xs ↔ xs = [c] := by
  rw [range_iff]
  constructor
  · rintro ⟨d, rfl, p, q⟩
    rw [Char.toNat_inj.mp (Nat.le_antisymm q p)]
  · rintro rfl
    exact ⟨c, rfl, Nat.le_refl _, Nat.le_refl _⟩

/-- One occurrence spells a value. Arbitrary repetition spells a list.
No unique factorization or progress hypothesis is needed for this direction. -/
theorem star_iff (spell : α → List Char)
    (unit : ∀ cs, Matches g e cs ↔ ∃ x, spell x = cs) :
    Matches g (.rep 0 none e) xs ↔ ∃ vs : List α, vs.flatMap spell = xs := by
  rw [Matches, Derives.rep_iff]
  constructor
  · rintro ⟨parts, lo, hi, each, eq⟩
    clear lo hi
    induction parts generalizing xs with
    | nil => exact ⟨[], by simpa using eq.symm⟩
    | cons w ws ih =>
      rw [List.flatten_cons] at eq
      obtain ⟨u, v, rfl, rfl, eqTail⟩ := List.append_eq_map_iff.mp eq
      obtain ⟨x, rfl⟩ := (unit u).mp (each _ List.mem_cons_self)
      obtain ⟨vs, rfl⟩ := ih (fun y h => each y (List.mem_cons_of_mem _ h)) eqTail.symm
      exact ⟨x :: vs, by simp⟩
  · rintro ⟨vs, rfl⟩
    refine ⟨vs.map (fun x => (spell x).map Char.toNat), Nat.zero_le _, by simp, ?_, ?_⟩
    · rintro w hw
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hw
      exact (unit _).mpr ⟨x, rfl⟩
    · simp [List.flatMap_def, Function.comp_def]

end Matches
end Abnf
