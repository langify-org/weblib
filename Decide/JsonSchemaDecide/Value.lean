import JsonData.Recursion
import JsonSchema.Value

namespace JsonSchema.Value
open Lean

/-- Translate Lean's JSON tree to the data model in Core §4.2.
TreeMap iteration canonicalizes member order. Put an explicit resource limit
on decimal expansion, matching Lean's positive exponent limit in magnitude. -/
def ofJson : Json → Except String Value
  | .null => .ok .null
  | .bool b => .ok (.boolean b)
  | .str s => .ok (.str s)
  | .num ⟨m, e⟩ => do
    if e > 100000 then throw "decimal scale exceeds 100000"
    return .num (Rat.ofInt m / 10 ^ e)
  | .arr xs => do
    return .arr (← xs.toList.attach.mapM fun x => ofJson x.val)
  | .obj fields => do
    return .obj (← fields.toList.attach.mapM fun p => do
      return (p.val.1, ← ofJson p.val.2))
termination_by j => sizeOf j
decreasing_by
  · simp; have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp x.property); omega
  · exact JsonData.member_smaller _ _ p.property

end JsonSchema.Value
