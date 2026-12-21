import JsonRpc.Response

namespace JsonRpc
open Lean

/-- A handler supplies only the part of the reply it can choose. -/
def Reply : Request → Type
  | .withId .. => Outcome
  | .notification .. => Unit

/-- §§4.1, 5. The protocol owns correlation and notification silence. -/
def respond : (m : Request) → Reply m → Option Response
  | .withId id _, outcome => some ⟨id, outcome⟩
  | .notification _, _ => none

theorem notification_silent (c : Call) (reply : Reply (.notification c)) :
    respond (.notification c) reply = none := rfl

theorem request_correlated (id : RequestId) (c : Call) (result : Outcome) :
    respond (.withId id c) result = some ⟨id, result⟩ := rfl

end JsonRpc
