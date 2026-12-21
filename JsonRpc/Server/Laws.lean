import JsonRpc.Server.Defs
import JsonRpc.Batch.Permutation

namespace JsonRpc
open Lean

theorem Protocol.Exchange.silent (h : Exchange api input out) :
    out = none ↔ notificationsOnly input := by
  cases input with
  | none =>
    obtain ⟨_, rfl, _⟩ := h
    simp [notificationsOnly]
  | some j =>
    cases j with
    | arr xs =>
      rcases xs with ⟨_ | ⟨x, xs⟩⟩
      · obtain ⟨_, rfl, _⟩ := h
        simp [notificationsOnly]
      · obtain ⟨vs, batch, output⟩ := h
        change out = none ↔ (x :: xs) ≠ [] ∧ ∀ v ∈ x :: xs, Spec.notification v
        rw [← batch.silent]
        cases vs <;> simp_all
    | _ => exact Item.silent h

theorem Compliant.silent (h : Compliant api server) (input) :
    server input = none ↔ Protocol.notificationsOnly input :=
  (h input).silent

theorem Compliant.notification_silent (h : Compliant api server)
    (input : Spec.request j (.notification c)) : server (some j) = none := by
  apply (h.silent _).mpr
  cases j with
  | arr => exact (by cases input.1.1)
  | _ => exact ⟨_, input⟩

theorem Protocol.Exchange.correlated (ok : Exchange api (some j) out)
    (input : Spec.request j (.withId rid c)) :
    ∃ v o, out = some v ∧ api.permits c o ∧ Spec.response v ⟨rid, o⟩ := by
  have single : Protocol.Item api j out := by
    cases j with
    | arr => exact (by cases input.1.1)
    | _ => exact ok
  exact single.correlated input

theorem Compliant.correlated (h : Compliant api server)
    (input : Spec.request j (.withId rid c)) :
    ∃ v o, server (some j) = some v ∧ api.permits c o ∧ Spec.response v ⟨rid, o⟩ :=
  (h _).correlated input

end JsonRpc
