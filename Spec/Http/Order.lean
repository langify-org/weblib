import Http.Fields

/-!
# Exactly which reorderings preserve all fields?
RFC 9110 §§5.1–5.3. The observable equivalence has a local presentation.
No sorting order on names and no uniqueness assumption on values is needed.
-/

namespace Http

/-- Local transformations on lines, without combining them. -/
inductive Reorders : Section → Section → Prop where
  | nil : Reorders [] []
  | cons : SameName f.name g.name → f.value = g.value → Reorders fs gs →
      Reorders (f :: fs) (g :: gs)
  | swap : ¬SameName a.name b.name → Reorders (a :: b :: fs) (b :: a :: fs)
  | trans : Reorders fs gs → Reorders gs hs → Reorders fs hs

theorem Reorders.refl (s : Section) : Reorders s s := by
  induction s with
  | nil => exact .nil
  | cons _ _ ih => exact .cons rfl rfl ih

theorem Reorders.sameFields (h : Reorders fs gs) : SameFields fs gs := by
  induction h with
  | nil => exact fun _ => rfl
  | @cons _ _ f g same eq _ ih =>
    intro n
    unfold SameName at same
    by_cases e : foldCase g.name = foldCase n <;> simp [values_cons, SameName, same, eq, ih n, e]
  | @swap a b fs ne =>
    intro n
    simp only [values_cons, SameName]
    unfold SameName at ne
    split <;> split <;> grind
  | trans _ _ left right => exact left.trans right

private theorem move {f : Field} (pre post : Section)
    (h : ∀ g ∈ pre, ¬SameName g.name f.name) :
    Reorders (f :: (pre ++ post)) (pre ++ f :: post) := by
  induction pre with
  | nil => exact .refl _
  | cons g gs ih =>
    obtain ⟨ne, rest⟩ := List.forall_mem_cons.mp h
    exact .trans (.swap (fun eq => ne (Eq.symm eq))) (.cons rfl rfl (ih rest))

private theorem first {f : Field} (h : values f.name gs = f.value :: vs) :
    ∃ tail, Reorders (f :: tail) gs := by
  induction gs with
  | nil => contradiction
  | cons g gs ih =>
    rw [values_cons] at h
    split at h
    · rename_i name
      exact ⟨gs, .cons (Eq.symm name) (List.cons.inj h).1.symm (.refl _)⟩
    · rename_i ne
      obtain ⟨tail, moved⟩ := ih h
      exact ⟨g :: tail, .trans (.swap (fun eq => ne (Eq.symm eq))) (.cons rfl rfl moved)⟩

private theorem cancel (h : SameFields (f :: fs) (f :: gs)) : SameFields fs gs := by
  intro n
  have eq := h n
  rw [values_cons, values_cons] at eq
  split at eq
  · exact (List.cons.inj eq).2
  · exact eq

/-- Completeness. Every observational equality can be realized by
case changes and swaps of adjacent lines with *different* names. -/
theorem SameFields.reorders (h : SameFields fs gs) : Reorders fs gs := by
  induction fs generalizing gs with
  | nil =>
    cases gs with
    | nil => exact .nil
    | cons g gs => simpa [values_cons, SameName] using h g.name
  | cons f fs ih =>
    have head : values f.name gs = f.value :: values f.name fs := by
      rw [← h f.name, values_cons, ite_eq_left (show SameName f.name f.name from rfl)]
    obtain ⟨tail, moved⟩ := first head
    exact .trans (.cons rfl rfl (ih (cancel (h.trans moved.sameFields.symm)))) moved

theorem sameFields_iff : SameFields fs gs ↔ Reorders fs gs :=
  ⟨SameFields.reorders, Reorders.sameFields⟩

/-- Move a line across a block without touching the order of its own name. -/
theorem move_preserves {f : Field} (pre post : Section)
    (h : ∀ g ∈ pre, ¬SameName g.name f.name) :
    SameFields (f :: (pre ++ post)) (pre ++ f :: post) :=
  (move pre post h).sameFields

end Http
