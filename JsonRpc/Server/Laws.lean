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

/-- Method invocations include ordinary notifications but exclude reserved names. -/
def expectedCall (j : Json) : Option Call :=
  match Message.decode j with
  | none => none
  | some (.request _ c) | some (.notification c) =>
    if c.method.startsWith "rpc." then none else some c

namespace Spec

/-- A notification is evaluated even though it contributes no response. -/
theorem Batch.calls (batch : Batch js t vs) :
    t.map Prod.fst = js.filterMap expectedCall := by
  induction batch with
  | nil => rfl
  | cons head _ ih =>
    cases head with
    | request input run _ | notification input run =>
      cases run with
      | reserved h _ | invoked h _ =>
        simp [expectedCall, (Message.decode_correct ..).mpr input, h, ih]
    | invalid bad _ =>
      simp [expectedCall, (Message.decode_none_iff _).mpr bad, ih]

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
      simp [expectedId, (Message.decode_none_iff _).mpr bad, output.2.1, ih]

def notification (j : Json) : Prop := ∃ c, message j (.notification c)

theorem Item.silent (item : Item j t out) : out = none ↔ Spec.notification j := by
  cases item with
  | notification input _ => exact iff_of_true rfl ⟨_, input⟩
  | invalid bad _ => exact iff_of_false (by simp) fun ⟨_, h⟩ => bad _ h
  | request input _ _ =>
    refine iff_of_false (by simp) ?_
    rintro ⟨_, h⟩
    cases message_unique input h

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
