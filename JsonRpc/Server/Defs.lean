import JsonRpc.Batch.Defs

namespace JsonRpc
open Lean

namespace Protocol

/-- §6. The empty array is invalid. A nonempty input yields either a nonempty
array or silence. An empty output array is never sent. -/
def array (api : Methods) (js : List Json) (out : Option Json) : Prop :=
  match js with
  | [] => ∃ v, out = some v ∧ Spec.diagnosticFor (-32600) v
  | j :: rest => ∃ vs, Batch api (j :: rest) vs ∧
      match vs with
      | [] => out = none
      | v :: more => out = some (.arr (v :: more).toArray)

/-- Input none denotes a parse failure. Output none denotes silence.
JSON null is a value on both sides. No particular parser or transport is assumed. -/
def Exchange (api : Methods) : Option Json → Option Json → Prop
  | none, out => ∃ v, out = some v ∧ Spec.diagnosticFor (-32700) v
  | some (.arr xs), out => array api xs.toList out
  | some j, out => Item api j out

def notificationsOnly : Option Json → Prop
  | none => False
  | some (.arr xs) => xs.toList ≠ [] ∧ ∀ j ∈ xs.toList, Spec.notification j
  | some j => Spec.notification j

end Protocol

/-- Total behavior on parsed inputs, including parse failures. Effectful servers
can instead establish `Protocol.Exchange` for each execution. -/
def Compliant (api : Methods) (server : Option Json → Option Json) : Prop :=
  ∀ input, Protocol.Exchange api input (server input)

end JsonRpc
