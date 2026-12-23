import JsonRpcServer
import JsonSchemaDecide

/-! The JSON-RPC boundary supplies evidence. The greeting function accepts only
an object containing exactly one field, a nonempty string named "name". -/
namespace Greeting
open JsonSchema

def nonempty : Schema := .allOf [.assertion (.type .string), .assertion (.minLength 1)]

def input := Schema.requiredObject [("name", nonempty)] (.anyOf [])

def name (v : input.Valid) :
    {s : String // v.val.lookup "name" = some (.str s) ∧ 1 ≤ s.length} := by
  have read := v.lookup_field "name" nonempty (by simp)
  generalize v.field "name" nonempty (by simp) = x at read
  obtain ⟨x, h⟩ := x
  cases x <;> simp [nonempty, Schema.Satisfies, Assertion.Holds, Kind.accepts] at h
  exact ⟨_, read, h⟩

theorem hasName (v : input.Valid) :
    ∃ s, v.val.lookup "name" = some (.str s) ∧ 1 ≤ s.length :=
  ⟨_, (name v).property⟩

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
