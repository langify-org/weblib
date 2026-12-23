import AbnfDecide
import Abnf.Decision
import Lean.Data.Json

open Lean Abnf

/-- A syntax-only probe can contain unresolved descriptions or recursion.
For word probes require an actual certificate, never interpret a missing
expansion bound as rejection. -/
private def observe (edition : Source.Edition) (source : String) (probes : List String) : IO Json := do
  if probes.isEmpty then return toJson (!(Source.read edition source).isEmpty)
  let [g] := Source.compile edition source
    | if (Source.read edition source).isEmpty then return toJson false
      else throw (IO.userError s!"expected one grammar: {repr source}")
  if ok : Covered g "root" 64 then
    return toJson (probes.map fun s => check g "root" 64 ok (s.toList.map Char.toNat))
  throw (IO.userError s!"no expansion certificate: {repr source}")

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let .ok (source, probes) := Json.parse line >>= fromJson? (α := String × List String)
      | throw (IO.userError "expected source and probes")
    let original ← observe .rfc5234 source probes
    let updated ← observe .rfc7405 source probes
    IO.println (toJson (original, updated)).compress
