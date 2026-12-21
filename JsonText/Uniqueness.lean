import JsonText.Grammar

namespace JsonText

theorem spells_nil_no_token (done : spells [] cs) : Token.next cs = none := by
  have empty : cs.dropWhile Token.ws = [] := by simpa [spells] using done
  unfold Token.next
  rw [empty]
  rfl

theorem spells_unique (p : spells ts cs) (q : spells us cs) : ts = us := by
  induction ts generalizing us cs with
  | nil =>
    cases us with
    | nil => rfl
    | cons => simp [spells, spells_nil_no_token p] at q
  | cons t ts ih =>
    cases us with
    | nil => simp [spells, spells_nil_no_token q] at p
    | cons u us =>
      cases h : Token.next cs with
      | none => simp [spells, h] at p
      | some pair =>
        cases pair
        simp [spells, h] at p q
        rw [p.1, q.1, ih p.2 q.2]

/-- A prefix fixes both the tree and the suffix left to the parent.
The induction also establishes this for array and object tails. -/
theorem Reads.unique (p : Reads ts v rest) :
    ∀ {w tail}, Reads ts w tail → v = w ∧ rest = tail := by
  induction p using Reads.rec
    (motive_2 := fun ts vs rest _ => ∀ {ws tail}, Elements ts ws tail → vs = ws ∧ rest = tail)
    (motive_3 := fun ts fs rest _ => ∀ {gs tail}, Members ts gs tail → fs = gs ∧ rest = tail)
  all_goals
    intros
    rename_i q
    cases q <;> try exact ⟨rfl, rfl⟩
  · rename_i h _; cases h
  · cases (by assumption : Reads (.endArray :: _) _ _)
  all_goals
    rename_i head tail _ _ _ _ a b
    obtain ⟨rfl, rfl⟩ := head a
    obtain ⟨rfl, rfl⟩ := tail b
    exact ⟨rfl, rfl⟩

/-- A text determines its entire tree, before any receiver chooses a policy. -/
theorem Text.unique (p : Text s v) (q : Text s w) : v = w := by
  obtain ⟨ts, h, a⟩ := p
  obtain ⟨us, k, b⟩ := q
  obtain rfl := spells_unique h k
  exact (a.unique b).1

end JsonText
