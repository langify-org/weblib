import Http.Commas

/-!
# When does a comma list have a unique interpretation?
RFC 9110 §§5.5 and 5.6.1. Local conditions on one member suffice.
Commas can occur inside it, and the OWS between two separators can
have several derivations. Neither affects the observed member data.
-/

namespace Http.ListRule

/-- A single member begins outside OWS and has a unique end and
value before a separator or the end of input. Include the empty
alternative so a syntactic comma cannot also start the member. -/
structure Delimited (p : Octets → α → Prop) : Prop where
  starts : ∀ {x a}, Member p x a → Stops wsp x
  cut : ∀ {x y a b u v}, Optional p x a → Optional p y b →
    Boundary u → Boundary v → x ++ u = y ++ v → a = b ∧ u = v

/-- A local proof principle for §5.5. Require a unique reading for
each individual member, ordinary field-value endpoints, and quotes
around data commas. The grammar need not otherwise be prefix-free. -/
theorem Delimited.of_quoted {p : Octets → α → Prop}
    (form : ∀ {x a}, p x a → FieldValue x ∧ CommasQuoted x)
    (unique : ∀ {x a b}, p x a → p x b → a = b) : Delimited p where
  starts h := by
    have no : ∀ b, fieldVChar b → wsp b = false := by decide +kernel
    exact fun b hb => no b ((form h.2).1.2.1 b hb)
  cut := by
    have shape {x a} (r : Optional p x a) : FieldValue x ∧ CommasQuoted x := by
      cases a with
      | none => rw [show x = [] from r]; exact ⟨by simp [FieldValue], .nil⟩
      | some => exact form r.2
    intro x y a b u v hx hy hu hv eq
    obtain ⟨vx, cx⟩ := shape hx
    obtain ⟨vy, cy⟩ := shape hy
    obtain ⟨rfl, rfl⟩ := cx.cut cy vx vy hu hv eq
    refine ⟨?_, rfl⟩
    cases a <;> cases b
    · rfl
    · exact (hy.1 hx).elim
    · exact (hx.1 hy).elim
    · exact congrArg some (unique hx.2 hy.2)

theorem token_delimited : Delimited TokenMember :=
  .of_quoted (fun h => ⟨h.1.fieldValue, .token h.1⟩) (fun a b => a.2.symm.trans b.2)

theorem quoted_delimited : Delimited Quoted.Reads :=
  .of_quoted (fun h => h.2.symm ▸ And.intro h.1.fieldValue (CommasQuoted.string h.1))
    (fun a b => a.unique b)

private theorem after_separator (hl : OWS l) (hl' : OWS l') (hr : OWS r) (hr' : OWS r')
    (eq : l ++ 44 :: (r ++ x) = l' ++ 44 :: (r' ++ y)) :
    x.dropWhile wsp = y.dropWhile wsp := by
  have stop (s) : Stops wsp (44 :: s) := .cons (by decide)
  have tail := (List.cons.inj ((stop _).unique (stop _) hl hl' eq).2).2
  have same := congrArg (List.dropWhile wsp) tail
  rwa [List.dropWhile_append_of_pos hr, List.dropWhile_append_of_pos hr'] at same

private theorem same_slots {p : Octets → α → Prop} (d : Delimited p)
    (h : Separated (Optional p) s xs) (k : Separated (Optional p) t ys) (eq : s = t) :
    xs = ys := by
  induction xs generalizing s t ys with
  | nil => exact (h.nonempty rfl).elim
  | cons a as ih =>
    cases h with
    | last first =>
      cases k with
      | last other =>
        obtain ⟨rfl, _⟩ := d.cut first other (.inl rfl) (.inl rfl) (by simp [eq])
        rfl
      | more other hl _ _ =>
        have impossible := (d.cut first other (.inl rfl) (.inr ⟨_, _, hl, rfl⟩)
          (by simpa using eq)).2
        simp at impossible
    | more first hl hr next =>
      cases k with
      | last other =>
        have impossible := (d.cut first other (.inr ⟨_, _, hl, rfl⟩) (.inl rfl)
          (by simpa using eq)).2
        simp at impossible
      | more other hl' hr' tail =>
        rw [List.append_assoc, List.append_assoc] at eq
        obtain ⟨rfl, ends⟩ := d.cut first other (.inr ⟨_, _, hl, rfl⟩) (.inr ⟨_, _, hl', rfl⟩) eq
        rw [ih (next.drop_ows d.starts) (tail.drop_ows d.starts)
          (after_separator hl hl' hr hr' ends)]

theorem Delimited.unique_slots (d : Delimited p)
    (h : Separated (Optional p) s xs) (k : Separated (Optional p) s ys) : xs = ys :=
  same_slots d h k rfl

/-- Changing tolerance or cardinality can affect acceptance but
cannot change a shared reading, even with quoted commas. -/
theorem Delimited.unique (d : Delimited p)
    (h : Receives p b budget s xs) (k : Receives p c limit s ys) : xs = ys := by
  obtain ⟨_, _, a, _, rfl⟩ := h
  obtain ⟨_, _, b, _, rfl⟩ := k
  rw [d.unique_slots a b]

/-- The number of vacancies determines the exact acceptance threshold. -/
theorem Delimited.accepts_iff (d : Delimited p) (h : Separated (Optional p) s slots) :
    Receives p b n s xs ↔
      b.Allows xs.length ∧ vacancies slots ≤ n ∧ slots.filterMap id = xs := by
  constructor
  · rintro ⟨count, _, other, ok, eq⟩
    rw [d.unique_slots h other]
    exact ⟨count, ok, eq⟩
  · exact fun ⟨count, ok, eq⟩ => ⟨count, _, h, ok, eq⟩

end Http.ListRule
