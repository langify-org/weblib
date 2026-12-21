import Lean.Data.Json
import JsonSchema.Formats

/-! Compare the actual checks available to providers, separately from
the annotation-only default dialect. Input never contains the verdicts. -/
open JsonSchema.Draft202012

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let .ok (.arr #[.str name, .str text]) := Lean.Json.parse line
      | throw (IO.userError "invalid format fixture")
    match provedFormats.find? (·.name == name) with
    | some fmt => IO.println (fmt.test text)
    | none => IO.println "null"
