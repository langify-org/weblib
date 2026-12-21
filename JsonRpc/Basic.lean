import Lean.Data.Json

namespace JsonRpc
open Lean

/-- Look up a JSON member without collapsing an explicit null into absence. -/
def member? (j : Json) (key : String) := (j.getObjVal? key).toOption

/-- §4. Even a null ID is present. Only an absent ID denotes a notification. -/
inductive RequestId where
  | string (value : String)
  | number (value : JsonNumber)
  | null

/-- §4.2. Parameters, when supplied, are positional or named. -/
structure Call where
  method : String
  params : Option Json.Structured := none

inductive Message where
  | request (id : RequestId) (call : Call)
  | notification (call : Call)

/-- §5.1. Omitted data and explicit JSON null are distinct. -/
structure Error where
  code : Int
  message : String
  data : Option Json := none

/-- §5. A response carries exactly one of result and error. -/
inductive Outcome where
  | success (result : Json)
  | failure (error : Error)

structure Response where
  id : RequestId
  outcome : Outcome

/-- A handler supplies only the part of the reply it can choose. -/
def Reply : Message → Type
  | .request .. => Outcome
  | .notification .. => Unit

/-- §§4.1, 5. The protocol owns correlation and notification silence. -/
def respond : (m : Message) → Reply m → Option Response
  | .request id _, outcome => some ⟨id, outcome⟩
  | .notification _, _ => none

end JsonRpc
