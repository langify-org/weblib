import JsonRpc.Server.Defs

namespace JsonRpc.Protocol
open Lean

/-- A system extension can alter a reply only for a reserved request.
This concerns the set of allowed responses, not the effects of notifications. -/
def ordinary (j : Json) : Prop :=
  ∀ rid c, Spec.message j (.request rid c) → c.method.startsWith "rpc." = false

def ordinaryInput : Option Json → Prop
  | none => True
  | some (.arr xs) => ∀ j ∈ xs.toList, ordinary j
  | some j => ordinary j

theorem Item.change_extensions (h : Item api j out) (safe : ordinary j) (ext : Contract) :
    Item {api with extensions := ext} j out := by
  cases h with
  | request input result output =>
    exact .request input ((api.change_extensions ext (safe _ _ input)).mpr result) output
  | notification input => exact .notification input
  | invalid bad err => exact .invalid bad err

theorem Aligned.change_extensions (h : Aligned api js vs) (safe : ∀ j ∈ js, ordinary j)
    (ext : Contract) : Aligned {api with extensions := ext} js vs := by
  induction h with
  | nil => exact .nil
  | cons head _ ih =>
    rw [List.forall_mem_cons] at safe
    exact .cons (head.change_extensions safe.1 ext) (ih safe.2)

theorem Batch.change_extensions (h : Batch api js vs) (safe : ∀ j ∈ js, ordinary j)
    (ext : Contract) : Batch {api with extensions := ext} js vs := by
  obtain ⟨ne, _, paired, perm⟩ := h
  exact ⟨ne, _, paired.change_extensions safe ext, perm⟩

theorem Exchange.change_extensions (h : Exchange api input out) (safe : ordinaryInput input)
    (ext : Contract) : Exchange {api with extensions := ext} input out := by
  cases input with
  | none => exact h
  | some j =>
    cases j with
    | arr xs =>
      rcases xs with ⟨_ | ⟨x, xs⟩⟩
      · exact h
      · obtain ⟨vs, batch, output⟩ := h
        exact ⟨vs, batch.change_extensions safe ext, output⟩
    | _ => exact Item.change_extensions h safe ext

end JsonRpc.Protocol
