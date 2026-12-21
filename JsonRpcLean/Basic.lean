import JsonRpc.Response

namespace JsonRpc
open Lean

/-- A handler supplies only the part of the reply it can choose. -/
def Reply : Message → Type
  | .request .. => Outcome
  | .notification .. => Unit

/-- §§4.1, 5. The protocol owns correlation and notification silence. -/
def respond : (m : Message) → Reply m → Option Response
  | .request id _, outcome => some ⟨id, outcome⟩
  | .notification _, _ => none

end JsonRpc
