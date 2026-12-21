import JsonRpcLean
import JsonSchemaLean

/-! The JSON-RPC boundary supplies evidence. The greeting function accepts only
an object containing exactly one field, a nonempty string named "name". -/
namespace Greeting
open JsonSchema

def input : Schema := .allOf [
  .assertion (.type .object),
  .assertion (.required ["name"]),
  .property "name" (.allOf [.assertion (.type .string), .assertion (.minLength 1)]),
  .additionalProperties ["name"] (.anyOf [])
]

def name? : Value → Option String
  | .obj fields => do
    let some (.str name) := fields.lookup "name" | none
    return name
  | _ => none

theorem hasName (v : input.Valid) :
    ∃ s, name? v.val = some s ∧ 1 ≤ s.length := by
  obtain ⟨v, h⟩ := v
  cases v <;> simp [input, Schema.Satisfies, Assertion.Holds, Kind.accepts] at h
  case obj fields _ =>
    cases found : fields.lookup "name" with
    | none =>
      obtain ⟨x, member⟩ := h.1
      have := List.lookup_eq_none_iff.mp found _ member
      simp at this
    | some x =>
      have valid := h.2.1 x found
      cases x <;> simp at valid
      exact ⟨_, by simp [name?, found], valid⟩

def name (v : input.Valid) : {s : String // 1 ≤ s.length} :=
  match h : name? v.val with
  | some s => ⟨s, by have := hasName v; simpa [h] using this⟩
  | none => by have := hasName v; simp [h] at this

def greet (v : input.Valid) : String := "Hello, " ++ (name v).val

def handle : JsonRpc.Handler Id := fun call => do
  if call.method != "greet" then return .error .methodNotFound
  let some params := call.params | return .error .invalidParams
  let .ok value := Value.ofJson params.toJson | return .error .invalidParams
  let some checked := input.check value | return .error .invalidParams
  return .ok (.str (greet checked))

end Greeting

def main : IO Unit := do
  let wire ← (← IO.getStdin).readToEnd
  if let some reply := JsonRpc.serve Greeting.handle wire then
    IO.println reply
