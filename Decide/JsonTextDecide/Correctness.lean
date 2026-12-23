import JsonTextDecide.Parser
import JsonTextDecide.Lexer

namespace JsonText.Parser

private def Sound (read : Reader α) (R : List Token → α → List Token → Prop) (n : Nat) :=
  ∀ {ts v rest}, read n ts = some (v, rest) → R ts v rest

/-- A successful derivation is valid even with a smaller recursion bound. -/
private theorem sound (n : Nat) :
    Sound value Reads n ∧ Sound elements Elements n ∧ Sound members Members n := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> intro ts v rest h <;> contradiction
  | succ n ih =>
    obtain ⟨val, arr, obj⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro ts v rest h
      rw [value.eq_def] at h
      split at h <;> simp_all only [Nat.succ.injEq] <;> subst_vars
      all_goals first | contradiction | (cases h; constructor; done) | skip
      all_goals
        obtain ⟨⟨_, _⟩, p, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨_, _⟩, q, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
      · exact .array (val p) (arr q)
      · exact .object (val p) (obj q)
    · intro ts vs rest h
      rw [elements.eq_def] at h
      split at h <;> simp_all only [Nat.succ.injEq] <;> subst_vars
      · cases h; exact .done
      · obtain ⟨⟨_, _⟩, p, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨_, _⟩, q, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        exact .more (val p) (arr q)
      · contradiction
    · intro ts fs rest h
      rw [members.eq_def] at h
      split at h <;> simp_all only [Nat.succ.injEq] <;> subst_vars
      · cases h; exact .done
      · obtain ⟨⟨_, _⟩, p, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨_, _⟩, q, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        exact .more (val p) (obj q)
      · contradiction

private def Complete (read : Reader α) (ts : List Token) (v : α) (rest : List Token) :=
  rest.length < ts.length ∧ ∀ n, ts.length ≤ n → read n ts = some (v, rest)

/-- Every value consumes input. Its entire token stream bounds both the first
child and the remaining siblings, so the parser cannot run out of steps. -/
private theorem complete (h : Reads ts v rest) : Complete value ts v rest := by
  induction h using Reads.rec
    (motive_2 := fun ts vs rest _ => Complete elements ts vs rest)
    (motive_3 := fun ts fs rest _ => Complete members ts fs rest)
  all_goals
    intros
    try
      constructor
      · simp only [List.length_cons]; omega
      · rintro (_ | n) bound
        · simp only [List.length_cons] at bound; omega
        · rfl
  all_goals
    rename_i a _ head tail
    obtain ⟨first, ih⟩ := head
    obtain ⟨last, it⟩ := tail
    simp only [Complete, List.length_cons]
    refine ⟨by omega, ?_⟩
    rintro (_ | n) bound
    · omega
    have left := ih n (by omega)
    have right := it n (by omega)
  · rw [value.eq_6 n _ (by rintro _ rfl; cases a), left]
    simp [right]
  · rw [value.eq_8, left]; simp [right]
  · rw [elements.eq_2, left]; simp [right]
  · rw [members.eq_2, left]; simp [right]

theorem value_iff : value ts.length ts = some (v, rest) ↔ Reads ts v rest :=
  ⟨(sound _).1, fun h => (complete h).2 _ (Nat.le_refl _)⟩

end JsonText.Parser
