import Abnf
import Mathlib.Computability.Language

/-! Optional bridge. Check this file in a Mathlib environment, not in the
default dependency graph. The grammar may be recursive. -/
namespace Abnf

def language (g : Grammar) (e : Expr) : Language Nat := {xs | Derives g e xs}

theorem language_alt (g : Grammar) (a b : Expr) :
    language g (.alt a b) = language g a + language g b := by
  apply Language.ext
  intro xs
  rw [Language.mem_add]
  exact Derives.alt_iff

theorem language_seq (g : Grammar) (a b : Expr) :
    language g (.seq a b) = language g a * language g b := by
  apply Language.ext
  intro xs
  rw [Language.mem_mul]
  change Derives _ _ _ ↔ ∃ u, Derives g a u ∧ ∃ v, Derives g b v ∧ u ++ v = xs
  rw [Derives.seq_iff]
  constructor
  · rintro ⟨u, v, p, q, rfl⟩
    exact ⟨u, p, v, q, rfl⟩
  · rintro ⟨u, p, v, q, rfl⟩
    exact ⟨u, v, p, q, rfl⟩

theorem language_star (g : Grammar) (a : Expr) :
    language g (.rep 0 none a) = KStar.kstar (language g a) := by
  apply Language.ext
  intro xs
  rw [Language.mem_kstar]
  change Derives _ _ _ ↔ _
  rw [Derives.rep_iff]
  constructor
  · rintro ⟨parts, _, _, h, rfl⟩
    exact ⟨parts, rfl, h⟩
  · rintro ⟨parts, rfl, h⟩
    exact ⟨parts, Nat.zero_le _, by simp, h, rfl⟩

end Abnf
