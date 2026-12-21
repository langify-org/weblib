import JsonRpc.Request

namespace JsonRpc
open Lean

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

namespace Spec

/-- §5.1. The decimal denotes an integer exactly when its scale divides the mantissa. -/
def integer (v : Option Json) (k : Int) : Prop :=
  ∃ n : JsonNumber, v = some (.num n) ∧ n.mantissa = k * 10 ^ n.exponent

def error (j : Json) (e : Error) : Prop :=
  integer (member? j "code") e.code ∧
  member? j "message" = some (.str e.message) ∧
  member? j "data" = e.data

/-- §5. Exactly one of result and error may be present. -/
def response (j : Json) (r : Response) : Prop :=
  member? j "jsonrpc" = some (.str "2.0") ∧
  member? j "id" = some (identifier r.id) ∧
  match r.outcome with
  | .success v => member? j "result" = some v ∧ member? j "error" = none
  | .failure e => member? j "result" = none ∧ ∃ v, member? j "error" = some v ∧ error v e

/-- Application and implementation-defined errors cannot claim reserved codes. -/
def methodCode (k : Int) : Prop :=
  k = -32601 ∨ k = -32602 ∨ k = -32603 ∨
  (-32099 ≤ k ∧ k ≤ -32000) ∨ k < -32768 ∨ -32000 < k

def methodOutcome : Outcome → Prop
  | .success _ => True
  | .failure e => methodCode e.code

def diagnosticFor (code : Int) (j : Json) : Prop :=
  ∃ e : Error, e.code = code ∧ response j ⟨.null, .failure e⟩

end Spec
end JsonRpc
