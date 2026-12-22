import Http.ListBoundary
import Http.Recovery

/-!
# Commas as data
RFC 9110 §§5.3, 5.5 and 5.6.4. A sufficient condition for a
field-specific grammar is that every double quote belongs to a
complete quoted-string and no comma occurs outside those strings.
No other byte is constrained by this condition.
-/

namespace Http

inductive CommasQuoted : Octets → Prop where
  | nil : CommasQuoted []
  | plain : b ≠ 34 → b ≠ 44 → CommasQuoted s → CommasQuoted (b :: s)
  | quoted : Quoted.Valid q → CommasQuoted s → CommasQuoted (q.spell ++ s)

namespace CommasQuoted

theorem append (a : CommasQuoted x) (b : CommasQuoted y) : CommasQuoted (x ++ y) := by
  induction a with
  | nil => exact b
  | plain l r _ ih => exact .plain l r ih
  | quoted ok _ ih => rw [List.append_assoc]; exact .quoted ok ih

theorem of_bytes (h : ∀ b ∈ x, b ≠ 34 ∧ b ≠ 44) : CommasQuoted x := by
  induction x with
  | nil => exact .nil
  | cons b bs ih =>
    obtain ⟨⟨a, c⟩, ok⟩ := List.forall_mem_cons.mp h
    exact .plain a c (ih ok)

theorem token (h : Token x) : CommasQuoted x :=
  of_bytes fun _ mem => (show ∀ b, tchar b → b ≠ 34 ∧ b ≠ 44 by decide +kernel) _ (h.2 _ mem)

theorem space (h : OWS x) : CommasQuoted x :=
  of_bytes fun _ mem => (show ∀ b, wsp b → b ≠ 34 ∧ b ≠ 44 by decide +kernel) _ (h _ mem)

theorem string (h : Quoted.Valid q) : CommasQuoted q.spell := by
  simpa using quoted h .nil

/-- No suffix can turn a separator following such a spelling into
data. Escaped double quotes inside a quoted-string are harmless. -/
theorem no_comma (h : CommasQuoted x) (rest : Octets) : ¬CommasQuoted (x ++ 44 :: rest) := by
  suffices ∀ y, CommasQuoted y → x ++ 44 :: rest ≠ y from fun k => this _ k rfl
  induction h with
  | nil =>
    intro y k
    cases k with
    | nil | quoted => simp [Quoted.spell]
    | plain _ comma => exact fun eq => comma (List.cons.inj eq).1.symm
  | plain l r _ ih =>
    intro y k
    cases k with
    | nil => simp
    | plain _ _ tail => exact fun eq => ih _ tail (List.cons.inj eq).2
    | quoted => simp [Quoted.spell, l]
  | quoted q _ ih =>
    intro y k
    rw [List.append_assoc]
    cases k with
    | nil => simp [Quoted.spell]
    | plain left => simp [Quoted.spell, Ne.symm left]
    | quoted p tail => exact fun eq => ih _ tail (Quoted.prefix_free q p eq).2

private theorem cut_plain (a : CommasQuoted x) (b : CommasQuoted y)
    (endX : u = [] ∨ ∃ t, u = 44 :: t) (endY : v = [] ∨ ∃ t, v = 44 :: t)
    (eq : x ++ u = y ++ v) : x = y := by
  have one {x y u v : Octets} (left : CommasQuoted x) (right : CommasQuoted y)
      (stop : u = [] ∨ ∃ t, u = 44 :: t)
      (longer : ∃ z, y = x ++ z ∧ u = z ++ v) : x = y := by
    obtain ⟨_ | ⟨c, cs⟩, rfl, rfl⟩ := longer
    · simp
    rcases stop with no | ⟨_, eq⟩
    · contradiction
    cases (List.cons.inj eq).1
    exact (left.no_comma _ right).elim
  exact (List.append_eq_append_iff.mp eq).elim (one a b endX) (fun h => (one b a endY h).symm)

/-- A comma or end of input determines both the complete member and
where its trailing separator whitespace begins. -/
theorem cut (a : CommasQuoted x) (b : CommasQuoted y)
    (hx : FieldValue x) (hy : FieldValue y)
    (hu : ListRule.Boundary u) (hv : ListRule.Boundary v)
    (eq : x ++ u = y ++ v) : x = y ∧ u = v := by
  have split {r} (h : ListRule.Boundary r) :
      ∃ ws tail, OWS ws ∧ r = ws ++ tail ∧ (tail = [] ∨ ∃ t, tail = 44 :: t) := by
    rcases h with rfl | ⟨l, t, ok, rfl⟩
    · exact ⟨[], [], by simp [OWS], rfl, .inl rfl⟩
    · exact ⟨_, _, ok, rfl, .inr ⟨_, rfl⟩⟩
  obtain ⟨l, _, left, rfl, endX⟩ := split hu
  obtain ⟨r, _, right, rfl, endY⟩ := split hv
  have first := cut_plain (a.append (.space left)) (b.append (.space right)) endX endY
    (by simpa using eq)
  have trim : Trimmed (x ++ l) x := hx.surround (l := []) (by simp [OWS]) left
  rw [first] at trim
  have same := trim.unique (hy.surround (l := []) (by simp [OWS]) right)
  exact ⟨same, List.append_cancel_left (same ▸ eq)⟩

end CommasQuoted
end Http
