import JsonRpcServer

/-! Specify the observable results first. The contract mentions no handler or trace. -/
namespace Ping
open JsonRpc

def failed (code : Int) (out : Outcome) : Prop :=
  ∃ e : Error, out = .failure e ∧ e.code = code

def api : Methods where
  application c out :=
    if c.method ≠ "ping" then failed (-32601) out
    else if c.params.isSome then failed (-32602) out
    else out = .success (.str "pong")
  extensions _ := failed (-32601)

def handle : Handler Id := fun c =>
  match c.method, c.params with
  | "ping", none => .ok (.str "pong")
  | "ping", _ => .error .invalidParams
  | _, _ => .error .methodNotFound

private theorem failed_of_standard (h : Semantics.standard code o) : failed code o := by
  cases o with
  | success => contradiction
  | failure e => exact ⟨e, rfl, h.1⟩

/-- The same method proof covers single requests, notifications, and every batch. -/
theorem compliant : Compliant api (Server.run handle) := by
  apply (Server.compliant handle).weaken
  intro c o allowed
  refine ⟨allowed.1, ?_⟩
  have h := allowed.2
  split at h
  next reserved =>
    rw [ite_eq_left reserved]
    exact failed_of_standard h
  next ordinary =>
    rw [ite_eq_right ordinary]
    obtain ⟨r, rfl, report⟩ := h
    by_cases ping : c.method = "ping"
    · cases hp : c.params <;> simp [api, handle, ping, hp, Semantics.reports] at report ⊢
      · exact report
      · exact failed_of_standard report
    · simp [api, handle, ping, Semantics.reports] at report ⊢
      exact failed_of_standard report

end Ping
