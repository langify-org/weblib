import JsonRpc.Response

namespace JsonRpc
open Lean

/-- Faults available to a method. Parse and envelope errors belong to the server.
The proof fields distinguish §5.1 server errors from application-defined codes. -/
inductive Fault where
  | methodNotFound
  | invalidParams
  | internalError
  | server (error : Error) (range : -32099 ≤ error.code ∧ error.code ≤ -32000)
  | application (error : Error) (range : error.code < -32768 ∨ -32000 < error.code)

abbrev Result := Except Fault Json

/-- The server retains the ID. A callback sees the method and parameters only. -/
abbrev Handler (F : Type → Type) := Call → F Result

end JsonRpc
