import JsonRpcServer.Wire.Printed
import JsonRpcServer.Server.Method

/-!
The server accepts one document. Each ordinary invocation contributes a call
and its reply to a logical trace, even for notifications. No log is needed at runtime.
-/

namespace JsonRpc.Semantics
open Lean

abbrev Trace := List (Call × Result)

def standard (code : Int) : Outcome → Prop
  | .failure e => e.code = code ∧ e.message ≠ "" ∧ e.data = none
  | .success _ => False

/-- §5.1. Only the method knows whether the arguments fit its signature. -/
def reports : Result → Outcome → Prop
  | .ok v, o => o = .success v
  | .error .methodNotFound, o => standard (-32601) o
  | .error .invalidParams, o => standard (-32602) o
  | .error .internalError, o => standard (-32603) o
  | .error (.server e _), o | .error (.application e _), o => o = .failure e

/-- §§4, 8. This server implements no rpc.* extensions. -/
inductive Evaluation (c : Call) : Trace → Outcome → Prop where
  | reserved (internalName : c.method.startsWith "rpc." = true) (error : standard (-32601) o) :
      Evaluation c [] o
  | invoked (ordinary : c.method.startsWith "rpc." = false) (result : reports r o) :
      Evaluation c [(c, r)] o

/-- The server uses a null ID when it cannot identify a valid request. -/
def diagnostic (code : Int) (j : Json) : Prop :=
  ∃ o, standard code o ∧ Spec.response j ⟨.null, o⟩

/-- One request, notification, or malformed element. No recursive batches. -/
inductive Item (j : Json) : Trace → Option Json → Prop where
  | request (input : Spec.request j (.withId rid c)) (run : Evaluation c t o)
      (output : Spec.response v ⟨rid, o⟩) : Item j t (some v)
  | notification (input : Spec.request j (.notification c)) (run : Evaluation c t o) :
      Item j t none
  | invalid (bad : ∀ m, ¬ Spec.request j m) (error : diagnostic (-32600) v) :
      Item j [] (some v)

/-- §6 allows reordering. This implementation preserves input order, including
repeated IDs. Each step accounts for one input, its calls and zero or one output. -/
inductive Batch : List Json → Trace → List Json → Prop where
  | nil : Batch [] [] []
  | cons (head : Item j t out) (tail : Batch js ts vs) :
      Batch (j :: js) (t ++ ts) (out.toList ++ vs)

/-- Empty input arrays give one error object. Nonempty batches give a nonempty
array or no document. A standalone request never produces an array. -/
def document (j : Json) (t : Trace) (out : Option Json) : Prop :=
  match j with
  | .arr xs =>
    match xs.toList with
    | [] => t = [] ∧ ∃ v, out = some v ∧ diagnostic (-32600) v
    | x :: rest => ∃ vs, Batch (x :: rest) t vs ∧
        match vs with
        | [] => out = none
        | v :: more => out = some (.arr (v :: more).toArray)
  | _ => Item j t out

/-- Exactly one input document. Parse errors produce a single diagnostic.
`Option.Rel` relates silence to silence and a payload to its printed text. -/
def exchange (wire : String) (t : Trace) (out : Option String) : Prop :=
  ∃ payload, Option.Rel Wire.Printed payload out ∧
    match Json.parse wire with
    | .error _ => t = [] ∧ ∃ v, payload = some v ∧ diagnostic (-32700) v
    | .ok j => document j t payload

end JsonRpc.Semantics
