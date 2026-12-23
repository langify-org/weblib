import JsonRpcServer.Conformance

namespace JsonRpc
open Lean

/-- The expected response ID for one element. Missing means silence, null
means either an explicit null ID or an unidentifiable request. -/
def expectedId (j : Json) : Option RequestId :=
  match Request.decode j with
  | none => some .null
  | some (.withId rid _) => some rid
  | some (.notification _) => none

/-- Method invocations include ordinary notifications but exclude reserved names. -/
def expectedCall (j : Json) : Option Call :=
  match Request.decode j with
  | none => none
  | some (.withId _ c) | some (.notification c) =>
    if c.method.startsWith "rpc." then none else some c

namespace Semantics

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
        simp [expectedCall, (Request.decode_correct ..).mpr input, h, ih]
    | invalid bad _ =>
      simp [expectedCall, (Request.decode_none_iff _).mpr bad, ih]

/-- A list equality, so losing or duplicating even a repeated ID is observable. -/
theorem Batch.ids (batch : Batch js t vs) :
    vs.map (member? · "id") = (js.filterMap expectedId).map (fun i => some (Spec.identifier i)) := by
  induction batch with
  | nil => rfl
  | cons head tail ih =>
    cases head with
    | request input _ output =>
      simp [expectedId, (Request.decode_correct ..).mpr input, output.2.1, ih]
    | notification input _ =>
      simp [expectedId, (Request.decode_correct ..).mpr input, ih]
    | invalid bad err =>
      obtain ⟨_, _, output⟩ := err
      simp [expectedId, (Request.decode_none_iff _).mpr bad, output.2.1, ih]

theorem Item.silent (item : Item j t out) : out = none ↔ Spec.notification j :=
  (item.refines (results := fun _ _ => True) (by simp)).silent

theorem Batch.silent (batch : Batch js t vs) : vs = [] ↔ ∀ j ∈ js, Spec.notification j :=
  (batch.refines (results := fun _ _ => True) (by simp)).silent

abbrev notificationsOnly (j : Json) := Protocol.notificationsOnly (some j)

theorem document_silent (ok : document j t out) : out = none ↔ notificationsOnly j :=
  (document_refines (results := fun _ _ => True) ok (by simp)).silent

theorem exchange_silent (ok : exchange wire t out) :
    out = none ↔ ∃ j, Json.parse wire = .ok j ∧ notificationsOnly j := by
  obtain ⟨payload, printed, casesOf⟩ := ok
  have silent : out = none ↔ payload = none := by cases printed <;> simp
  rw [silent]
  cases h : Json.parse wire <;> rw [h] at casesOf
  · obtain ⟨_, _, rfl, _⟩ := casesOf
    simp
  · simp [document_silent casesOf]

end Semantics

theorem serve_pure_correct (invoke : Handler Id) (wire : String) :
    ∃ t, (∀ e ∈ t, invoke e.1 = e.2) ∧ Semantics.exchange wire t (serve invoke wire) :=
  (serve_correct invoke wire).pure_result

theorem serveIO_silent (invoke : Handler IO) (wire : String) (s : Semantics.World) :
    (serveIO invoke wire s).val = none ↔
      ∃ j, Json.parse wire = .ok j ∧ Semantics.notificationsOnly j := by
  obtain ⟨_, _, ok⟩ := serveIO_correct invoke wire s
  exact Semantics.exchange_silent ok

end JsonRpc
