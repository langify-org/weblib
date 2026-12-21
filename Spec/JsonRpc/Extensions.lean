import JsonRpc.Response

namespace JsonRpc

/-- A method contract may admit several outcomes, as with stateful methods. -/
abbrev Contract := Call → Outcome → Prop

/-- §§4, 8. The application and system extensions have disjoint name spaces. -/
structure Methods where
  application : Contract
  extensions : Contract

namespace Methods

def permits (api : Methods) (c : Call) (o : Outcome) : Prop :=
  Spec.methodOutcome o ∧
    if c.method.startsWith "rpc." then api.extensions c o else api.application c o

theorem ordinary (api : Methods) (h : c.method.startsWith "rpc." = false) :
    api.permits c o ↔ Spec.methodOutcome o ∧ api.application c o := by
  simp [permits, h]

theorem reserved (api : Methods) (h : c.method.startsWith "rpc." = true) :
    api.permits c o ↔ Spec.methodOutcome o ∧ api.extensions c o := by
  simp [permits, h]

/-- Changing system extensions preserves exactly the permitted ordinary outcomes. -/
theorem change_extensions (api : Methods) (ext : Contract)
    (h : c.method.startsWith "rpc." = false) :
    {api with extensions := ext}.permits c o ↔ api.permits c o := by
  rw [ordinary _ h, ordinary _ h]

end Methods
end JsonRpc
