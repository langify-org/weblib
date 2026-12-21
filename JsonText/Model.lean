import JsonText.Interoperability
import JsonText.Uniqueness

namespace JsonText

/-- A receiver chooses representations for the six kinds of values.
The common profile requires unique names and Unicode scalar strings. -/
structure Model (α : Type) where
  null : α
  boolean : Bool → α
  num : Number → α
  str : String → α
  arr : List α → α
  obj : List (String × α) → α

namespace Model

def interpret (m : Model α) : Value → Option α
  | .null => some m.null
  | .boolean b => some (m.boolean b)
  | .num n => some (m.num n)
  | .str s => m.str <$> s.decode
  | .arr xs => m.arr <$> xs.mapM (interpret m)
  | .obj fs =>
    if (fs.map Prod.fst).Nodup then
      m.obj <$> fs.mapM fun p => do return (← p.1.decode, ← interpret m p.2)
    else none
termination_by t => sizeOf t
decreasing_by
  all_goals first | decreasing_tactic |
    (have := List.sizeOf_lt_of_mem (by assumption : p ∈ fs); cases p; simp at *; omega)

private theorem mapM_defined {f : α → Option β} {xs : List α} :
    (xs.mapM f).isSome ↔ ∀ x ∈ xs, (f x).isSome := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapM_cons, List.forall_mem_cons, ← ih]
    cases f x <;> cases xs.mapM f <;> simp

private theorem field_defined (m : Model α) (p : JsonText.Units × JsonText.Value) :
    (do return (← p.1.decode, ← interpret m p.2) : Option (String × α)).isSome ↔
      (∃ t, JsonText.Units.encode t = p.1) ∧ (interpret m p.2).isSome := by
  simp only [Option.isSome_iff_exists, ← JsonText.Units.decode_iff]
  cases p.1.decode <;> cases interpret m p.2 <;> simp

/-- The two restrictions are necessary and sufficient, even in nested values. -/
theorem defined (m : Model α) (t : JsonText.Value) :
    (interpret m t).isSome ↔ t.UniqueNames ∧ t.ScalarStrings := by
  cases t <;> simp only [interpret, JsonText.Value.UniqueNames, JsonText.Value.ScalarStrings]
  case arr xs =>
    rw [Option.map_eq_map, Option.isSome_map, mapM_defined]
    have ih (v) (h : v ∈ xs) := defined m v
    simp +contextual only [ih, forall_and]
  case obj fs =>
    split
    · rw [Option.map_eq_map, Option.isSome_map, mapM_defined]
      have ih (p) (h : p ∈ fs) := defined m p.2
      simp +contextual only [field_defined, ih, forall_and]
      simp only [*, true_and, and_left_comm]
    · simp [*]
  all_goals simp [Option.isSome_iff_exists, JsonText.Units.decode_iff]
termination_by sizeOf t
decreasing_by
  all_goals first | decreasing_tactic |
    (have := List.sizeOf_lt_of_mem h; cases p; simp at *; omega)

def Denotes (m : Model α) (s : String) (v : α) : Prop :=
  ∃ t, Text s t ∧ m.interpret t = some v

variable {m : Model α}

theorem Denotes.unique (a : m.Denotes s v) (b : m.Denotes s w) : v = w := by
  obtain ⟨_, p, hp⟩ := a
  obtain ⟨_, q, hq⟩ := b
  obtain rfl := p.unique q
  exact Option.some.inj (hp.symm.trans hq)

theorem denotes_iff (m : Model α) (h : Text s t) :
    (∃ v, m.Denotes s v) ↔ t.UniqueNames ∧ t.ScalarStrings := by
  rw [← m.defined, Option.isSome_iff_exists]
  constructor
  · rintro ⟨v, _, p, q⟩
    obtain rfl := h.unique p
    exact ⟨v, q⟩
  · rintro ⟨v, p⟩
    exact ⟨v, t, h, p⟩

/-- Choosing a representation cannot change which texts have a value. -/
theorem same_domain (m : Model α) (n : Model β) :
    (∃ v, m.Denotes s v) ↔ ∃ w, n.Denotes s w := by
  by_cases h : Grammatical s
  · obtain ⟨_, p⟩ := h
    rw [m.denotes_iff p, n.denotes_iff p]
  · constructor <;> rintro ⟨_, t, p, _⟩ <;> exact (h ⟨t,p⟩).elim

end Model
end JsonText
