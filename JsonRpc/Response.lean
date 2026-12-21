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

private theorem integer_unique (a : integer v k) (b : integer v l) : k = l := by
  obtain ⟨n, rfl, hk⟩ := a
  obtain ⟨m, same, hl⟩ := b
  cases same
  exact Int.eq_of_mul_eq_mul_right (Int.pow_ne_zero (by decide)) (hk.symm.trans hl)

private theorem error_unique (a : error j e) (b : error j f) : e = f := by
  have code := integer_unique a.1 b.1
  have msg := a.2.1.symm.trans b.2.1
  have data := a.2.2.symm.trans b.2.2
  cases e <;> cases f <;> simp_all

/-- §5 determines one response, including the integer value of an error code. -/
theorem response_unique (a : response j r) (b : response j s) : r = s := by
  rcases r with ⟨i, x | e⟩ <;> rcases s with ⟨k, y | f⟩ <;>
    have ids := a.2.1.symm.trans b.2.1 <;>
    have same : i = k := identifier_injective (Option.some.inj ids)
  · have value := a.2.2.1.symm.trans b.2.2.1
    simp_all
  · cases a.2.2.1.symm.trans b.2.2.1
  · cases a.2.2.1.symm.trans b.2.2.1
  · obtain ⟨_, v, hv, he⟩ := a.2.2
    obtain ⟨_, w, hw, hf⟩ := b.2.2
    cases hv.symm.trans hw
    rw [same, error_unique he hf]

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
