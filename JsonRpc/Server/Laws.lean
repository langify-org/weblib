import JsonRpc.Server.IO

namespace JsonRpc
open Lean

/-- The expected response ID for one element. Missing means silence, null
means either an explicit null ID or an unidentifiable request. -/
def expectedId (j : Json) : Option RequestId :=
  match Message.decode j with
  | none => some .null
  | some (.request rid _) => some rid
  | some (.notification _) => none

namespace Spec

private theorem invalid_decode (bad : ∀ m, ¬ message j m) : Message.decode j = none := by
  cases h : Message.decode j with
  | none => rfl
  | some m => exact (bad m ((Message.decode_correct j m).mp h)).elim

/-- A list equality, so losing or duplicating even a repeated ID is observable. -/
theorem Batch.ids (batch : Batch js t vs) :
    vs.map (member? · "id") = (js.filterMap expectedId).map (fun i => some (identifier i)) := by
  induction batch with
  | nil => rfl
  | cons head tail ih =>
    cases head with
    | request input _ output =>
      simp [expectedId, (Message.decode_correct ..).mpr input, output.2.1, ih]
    | notification input _ =>
      simp [expectedId, (Message.decode_correct ..).mpr input, ih]
    | invalid bad err =>
      obtain ⟨_, _, output⟩ := err
      simp [expectedId, invalid_decode bad, output.2.1, ih]

def notification (j : Json) : Prop := ∃ c, message j (.notification c)

theorem Item.silent (item : Item j t out) : out = none ↔ Spec.notification j := by
  cases item with
  | notification input _ => exact iff_of_true rfl ⟨_, input⟩
  | invalid bad _ => exact iff_of_false (by simp) fun ⟨_, h⟩ => bad _ h
  | request input _ _ =>
    refine iff_of_false (by simp) ?_
    rintro ⟨_, h⟩
    have h₁ := (Message.decode_correct ..).mpr input
    have h₂ := (Message.decode_correct ..).mpr h
    rw [h₁] at h₂
    cases h₂

theorem Batch.silent (batch : Batch js t vs) : vs = [] ↔ ∀ j ∈ js, notification j := by
  induction batch with
  | nil => simp
  | cons head _ ih => simp [ih, ← head.silent]

/-- Empty batches are invalid, so even they receive a reply. -/
def notificationsOnly (j : Json) : Prop :=
  match j with
  | .arr xs => xs.toList ≠ [] ∧ ∀ x ∈ xs.toList, notification x
  | _ => notification j

theorem document_silent (ok : document j t out) : out = none ↔ notificationsOnly j := by
  cases j with
  | arr xs =>
    rcases xs with ⟨_ | ⟨x, xs⟩⟩
    · obtain ⟨_, _, rfl, _⟩ := ok
      simp [notificationsOnly]
    · obtain ⟨vs, batch, output⟩ := ok
      change out = none ↔ (x :: xs) ≠ [] ∧ ∀ v ∈ x :: xs, notification v
      rw [← batch.silent]
      cases vs <;> simp_all
  | _ => exact Item.silent ok

theorem exchange_silent (ok : exchange wire t out) :
    out = none ↔ ∃ j, Json.parse wire = .ok j ∧ notificationsOnly j := by
  obtain ⟨payload, printed, casesOf⟩ := ok
  have silent : out = none ↔ payload = none := by cases printed <;> simp
  rw [silent]
  cases h : Json.parse wire <;> rw [h] at casesOf
  · obtain ⟨_, _, rfl, _⟩ := casesOf
    simp
  · simp [document_silent casesOf]

end Spec

theorem serve_pure_correct (invoke : Handler Id) (wire : String) :
    ∃ t, (∀ e ∈ t, invoke e.1 = e.2) ∧ Spec.exchange wire t (serve invoke wire) :=
  (serve_correct invoke wire).pure_result

theorem serveIO_silent (invoke : Handler IO) (wire : String) (s : Void IO.RealWorld) :
    (serveIO invoke wire s).val = none ↔
      ∃ j, Json.parse wire = .ok j ∧ Spec.notificationsOnly j := by
  obtain ⟨_, _, ok⟩ := serveIO_correct invoke wire s
  exact Spec.exchange_silent ok

end JsonRpc
