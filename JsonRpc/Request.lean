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

namespace Spec

def identifier : RequestId → Json
  | .string s => .str s
  | .number n => .num n
  | .null => .null

def call (j : Json) (c : Call) : Prop :=
  member? j "jsonrpc" = some (.str "2.0") ∧
  member? j "method" = some (.str c.method) ∧
  member? j "params" = c.params.map Json.Structured.toJson

/-- §4. A notification omits the ID entirely. -/
def message (j : Json) : Message → Prop
  | .request id c => call j c ∧ member? j "id" = some (identifier id)
  | .notification c => call j c ∧ member? j "id" = none

private theorem call_unique (a : call j c) (b : call j d) : c = d := by
  have hm := a.2.1.symm.trans b.2.1
  have hp := a.2.2.symm.trans b.2.2
  rcases c with ⟨_, _ | (_ | _)⟩ <;> rcases d with ⟨_, _ | (_ | _)⟩ <;>
    simp_all [Json.Structured.toJson]

/-- §4 determines a unique message without committing to a decoding algorithm. -/
theorem message_unique (a : message j m) (b : message j n) : m = n := by
  cases m <;> cases n <;> unfold message at a b <;>
    have same := call_unique a.1 b.1 <;> have ids := a.2.symm.trans b.2
  · rename_i i _ k _
    cases i <;> cases k <;> simp_all [identifier]
  · contradiction
  · contradiction
  · rw [same]

def notification (j : Json) : Prop := ∃ c, message j (.notification c)

end Spec
end JsonRpc
