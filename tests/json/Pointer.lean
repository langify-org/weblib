import JsonPointer.Derived
import Lean.Data.Json

/-! Native boundary for comparing RFC 6901 interpretations. Only the raw
input crosses stdin. JSON null distinguishes rejection from the root []. -/
def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let .ok (.str s) := Lean.Json.parse line | throw (IO.userError "expected a JSON string")
    IO.println (Lean.toJson (JsonPointer.Derived.parse s)).compress
