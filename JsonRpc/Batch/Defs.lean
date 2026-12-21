import JsonRpc.Extension

namespace JsonRpc.Protocol
open Lean

/-- One element, including malformed input. Silence concerns output only. -/
inductive Item (api : Methods) (j : Json) : Option Json → Prop where
  | request (input : Spec.message j (.request rid c)) (result : api.permits c o)
      (output : Spec.response v ⟨rid, o⟩) : Item api j (some v)
  | notification (input : Spec.message j (.notification c)) : Item api j none
  | invalid (bad : ∀ m, ¬ Spec.message j m) (error : Spec.diagnosticFor (-32600) v) :
      Item api j (some v)

theorem Item.silent (item : Item api j out) : out = none ↔ Spec.notification j := by
  cases item with
  | notification input => exact iff_of_true rfl ⟨_, input⟩
  | invalid bad _ => exact iff_of_false (by simp) fun ⟨_, h⟩ => bad _ h
  | request input _ _ =>
    refine iff_of_false (by simp) ?_
    rintro ⟨_, h⟩
    cases Spec.message_unique input h

theorem Item.correlated (item : Item api j out) (input : Spec.message j (.request rid c)) :
    ∃ v o, out = some v ∧ api.permits c o ∧ Spec.response v ⟨rid, o⟩ := by
  cases item with
  | request h accepted response =>
    cases Spec.message_unique input h
    exact ⟨_, _, rfl, accepted, response⟩
  | notification h => cases Spec.message_unique input h
  | invalid bad _ => exact (bad _ input).elim

/-- Pair each input with its output, if any. This witness imposes no schedule. -/
inductive Aligned (api : Methods) : List Json → List Json → Prop where
  | nil : Aligned api [] []
  | cons (head : Item api j out) (tail : Aligned api js vs) :
      Aligned api (j :: js) (out.toList ++ vs)

/-- §6. A batch may return its responses in any order. -/
def Batch (api : Methods) (js vs : List Json) : Prop :=
  js ≠ [] ∧ ∃ ordered, Aligned api js ordered ∧ ordered.Perm vs

end JsonRpc.Protocol
