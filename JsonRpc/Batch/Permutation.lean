import JsonRpc.Batch.Defs

namespace JsonRpc.Protocol
open Lean
open scoped Classical

theorem Batch.permute (h : Batch api js vs) (p : vs.Perm ws) : Batch api js ws := by
  obtain ⟨ne, ordered, paired, order⟩ := h
  exact ⟨ne, ordered, paired, order.trans p⟩

theorem Aligned.silent (h : Aligned api js vs) :
    vs = [] ↔ ∀ j ∈ js, Spec.notification j := by
  induction h with
  | nil => simp
  | cons head _ ih => simp [ih, head.silent]

theorem Batch.silent (h : Batch api js vs) :
    vs = [] ↔ ∀ j ∈ js, Spec.notification j := by
  obtain ⟨_, ordered, paired, order⟩ := h
  rw [← paired.silent, ← List.length_eq_zero_iff, ← order.length_eq, List.length_eq_zero_iff]

/-- The expected ID comes from the fields themselves. Invalid items have a null ID. -/
noncomputable def responseId (j : Json) : Option Json :=
  if Spec.notification j then none
  else if ∃ m, Spec.request j m then member? j "id" else some .null

theorem Aligned.ids (h : Aligned api js vs) :
    vs.map (member? · "id") = (js.filterMap responseId).map some := by
  induction h with
  | nil => rfl
  | cons head _ ih =>
    have silent := head.silent
    cases head with
    | request input _ output =>
      have valid : ∃ m, Spec.request _ m := ⟨_, input⟩
      simp [responseId, ← silent, valid, input.2, output.2.1, ih]
    | notification input => simp [responseId, ← silent, ih]
    | invalid bad err =>
      obtain ⟨_, _, output⟩ := err
      simp [responseId, ← silent, bad, output.2.1, Spec.identifier, ih]

/-- Permutations retain multiplicities, including repeated IDs. -/
theorem Batch.ids (h : Batch api js vs) :
    (vs.map (member? · "id")).Perm ((js.filterMap responseId).map some) := by
  obtain ⟨_, ordered, paired, order⟩ := h
  rw [← paired.ids]
  exact order.symm.map _

end JsonRpc.Protocol
