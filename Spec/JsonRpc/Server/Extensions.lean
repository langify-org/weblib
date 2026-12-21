import JsonRpc.Server.Defs

namespace JsonRpc
open Lean

namespace Protocol

/-- Only requests bearing an ID can constrain the permitted responses. -/
def ForRequests (p : Call → Prop) (j : Json) : Prop :=
  ∀ rid c, Spec.request j (.withId rid c) → p c

def ForInput (p : Call → Prop) : Option Json → Prop
  | none => True
  | some (.arr xs) => ∀ j ∈ xs.toList, ForRequests p j
  | some j => ForRequests p j

section
variable {api other : Methods} {p : Call → Prop}
  (allow : ∀ c o, p c → api.permits c o → other.permits c o)
include allow

private theorem Item.weaken (h : Item api j out) (safe : ForRequests p j) :
    Item other j out := by
  cases h with
  | request input result output => exact .request input (allow _ _ (safe _ _ input) result) output
  | notification input => exact .notification input
  | invalid bad err => exact .invalid bad err

private theorem Aligned.weaken (h : Aligned api js vs) (safe : ∀ j ∈ js, ForRequests p j) :
    Aligned other js vs := by
  induction h with
  | nil => exact .nil
  | cons head _ ih =>
    rw [List.forall_mem_cons] at safe
    exact .cons (head.weaken allow safe.1) (ih safe.2)

/-- Transfer an entire exchange by checking only the calls that can produce replies. -/
theorem Exchange.weaken (h : Exchange api input out) (safe : ForInput p input) :
    Exchange other input out := by
  cases input with
  | none => exact h
  | some j =>
    cases j with
    | arr xs =>
      rcases xs with ⟨_ | ⟨x, xs⟩⟩
      · exact h
      · obtain ⟨vs, ⟨ne, ordered, paired, perm⟩, output⟩ := h
        exact ⟨vs, ⟨ne, ordered, paired.weaken allow safe, perm⟩, output⟩
    | _ => exact Item.weaken allow h safe

end

abbrev ordinaryInput := ForInput (fun c => c.method.startsWith "rpc." = false)

/-- Changing extensions preserves allowed replies on ordinary requests.
Notifications may still have different effects. -/
theorem Exchange.change_extensions (h : Exchange api input out) (safe : ordinaryInput input)
    (ext : Contract) : Exchange {api with extensions := ext} input out :=
  h.weaken (fun _ _ ordinary => (api.change_extensions ext ordinary).mpr) safe

end Protocol

/-- To verify a server against a new contract, prove inclusion one method at a time. -/
theorem Compliant.weaken {api other : Methods} (h : Compliant api server)
    (allow : ∀ c o, api.permits c o → other.permits c o) : Compliant other server := by
  intro input
  apply (h input).weaken (p := fun _ => True) (fun c o _ => allow c o)
  cases input with
  | none => trivial
  | some j => cases j <;> simp [Protocol.ForInput, Protocol.ForRequests]

end JsonRpc
