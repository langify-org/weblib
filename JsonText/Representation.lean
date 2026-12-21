import JsonText.Conformance
import JsonText.Model

namespace JsonText

private theorem space (h : spells ts cs) : spells ts (' ' :: cs) := by
  cases ts with
  | nil => exact h
  | cons => exact h

theorem spells_exists (ts : List Token) : ∃ cs, spells ts cs := by
  induction ts with
  | nil => exact ⟨[], rfl⟩
  | cons t ts ih =>
    obtain ⟨cs, p⟩ := ih
    obtain ⟨input, h⟩ := t.writable cs
    exact ⟨input, by simp [spells, h, space p]⟩

private def Writable (v : Value) := ∀ rest, ∃ ts, Reads ts v rest

private theorem elements (xs : List Value) (h : ∀ x ∈ xs, Writable x) (rest) :
    ∃ ts, Elements ts xs rest := by
  induction xs with
  | nil => exact ⟨_, .done⟩
  | cons x xs ih =>
    obtain ⟨mid, tail⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    obtain ⟨ts, head⟩ := h x List.mem_cons_self mid
    exact ⟨_, .more head tail⟩

private theorem members (fs : List (Units × Value)) (h : ∀ f ∈ fs, Writable f.2) (rest) :
    ∃ ts, Members ts fs rest := by
  induction fs with
  | nil => exact ⟨_, .done⟩
  | cons p fs ih =>
    obtain ⟨mid, tail⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    obtain ⟨ts, head⟩ := h p List.mem_cons_self mid
    exact ⟨_, .more head tail⟩

private theorem writable (v : Value) : Writable v := by
  intro rest
  cases v with
  | null => exact ⟨_, .null⟩
  | boolean => exact ⟨_, .boolean⟩
  | num => exact ⟨_, .num⟩
  | str => exact ⟨_, .str⟩
  | arr xs =>
    cases xs with
    | nil => exact ⟨_, .emptyArray⟩
    | cons x xs =>
      obtain ⟨mid, tail⟩ := elements xs (fun y h => writable y) rest
      obtain ⟨ts, head⟩ := writable x mid
      exact ⟨_, .array head tail⟩
  | obj fs =>
    cases fs with
    | nil => exact ⟨_, .emptyObject⟩
    | cons p fs =>
      obtain ⟨mid, tail⟩ := members fs (fun q h => writable q.2) rest
      obtain ⟨ts, head⟩ := writable p.2 mid
      exact ⟨_, .object head tail⟩
termination_by sizeOf v
decreasing_by
  all_goals first
    | decreasing_tactic
    | (have := List.sizeOf_lt_of_mem h; cases q; simp at *; omega)
    | (cases p; simp; omega)

/-- Every grammar tree, even with duplicate names and unpaired escapes, has a text. -/
theorem representable (v : Value) : ∃ s, Text s v := by
  obtain ⟨ts, p⟩ := writable v []
  obtain ⟨cs, h⟩ := spells_exists ts
  exact ⟨String.ofList cs, ts, by simpa using h, p⟩

/-- There exists a total generator for the entire tree language. -/
theorem encoder_exists : ∃ write, Encodes id write :=
  ⟨fun v => Classical.choose (representable v), fun v => Classical.choose_spec (representable v)⟩

/-- Characterize the image of an arbitrary receiver at the tree level,
independently of whitespace, escaping or parser implementation. -/
theorem Model.representable_iff (m : Model α) (a : α) :
    (∃ s, m.Denotes s a) ↔ ∃ tree, m.interpret tree = some a := by
  constructor
  · rintro ⟨_, tree, _, h⟩
    exact ⟨tree, h⟩
  · rintro ⟨tree, h⟩
    obtain ⟨s, p⟩ := representable tree
    exact ⟨s, tree, p, h⟩

end JsonText
