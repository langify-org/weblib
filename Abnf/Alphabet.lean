import Abnf

/-! Compute a sufficient condition for a delimiter to be absent from
every word. An unfinished expansion yields no certificate. -/
namespace Abnf

def excludes (g : Grammar) (c : Nat) : Nat → Expr → Bool
  | 0, _ => false
  | _+1, .empty => true
  | _+1, .range a b => c < a || b < c
  | n+1, .ref name => (g.lookup name).any (excludes g c n)
  | n+1, .alt a b | n+1, .seq a b => excludes g c n a && excludes g c n b
  | n+1, .rep _ _ e => excludes g c n e

theorem excludes_sound (h : excludes g c n e) (p : Derives g e xs) : c ∉ xs := by
  induction n generalizing xs e with
  | zero => contradiction
  | succ n ih =>
    cases p with
    | empty => simp
    | range lo hi =>
      simp only [excludes, Bool.or_eq_true, decide_eq_true_eq] at h
      simp only [List.mem_singleton]
      omega
    | ref found p =>
      rw [excludes, found] at h
      exact ih h p
    | left p => exact ih (Bool.and_eq_true_iff.mp h).1 p
    | right p => exact ih (Bool.and_eq_true_iff.mp h).2 p
    | seq p q =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      simp [ih a p, ih b q]
    | rep parts _ _ each =>
      intro mem
      obtain ⟨xs, inParts, seen⟩ := List.mem_flatten.mp mem
      exact ih h (each xs inParts) seen

end Abnf
