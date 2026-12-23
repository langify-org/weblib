import Lean.Data.Json
import JsonTextDecide
import JsonSchema.Document
import JsonSchemaDecide.Correctness

/-! Published schemas use the same Lean URI checks and resolution as the
document model. Only regex search uses an externally supplied table. -/
open JsonSchema JsonSchema.Draft202012

private def strings (v : Value) : List String :=
  match v with
  | .arr xs => xs.filterMap fun x => match x with | .str s => some s | _ => none
  | _ => []

private def compareGroup (line : String) : Except String (List Bool) := do
  let some (.arr [schema, .arr instances, .obj resources, .arr patterns]) :=
    (JsonText.parse line).bind fromTree | throw "invalid fixture"
  let rules : Syntax := { regex := fun _ => true, metaSchemas := resources }
  let decode := fun v => (read rules v).mapError (fun e => reprStr e)
  let search := fun pattern subject =>
    patterns.any fun row => strings row == [pattern, subject]
  let remote ← resources.mapM fun (uri, raw) => do
    let doc ← decode raw
    let some index := discover resolveAddress uri [(uri, "")] doc | throw "unresolved remote"
    return index
  let env : Environment := {
    search, test := Schema.validate,
    correct := Schema.validate_conforms, external := remote.flatten }
  let d ← decode schema
  instances.mapM fun v => do
    match Draft202012.run env "https://example.invalid/root" d v 128 with
    | .ok r => return r.success
    | .error .depth => throw "depth"
    | .error .invalidId => throw "invalid id"
    | .error .collision => throw "address collision"
    | .error (.unresolved ref) => throw s!"unresolved {ref}"

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match compareGroup line with
    | .ok results => IO.println (Lean.toJson results).compress
    | .error msg => IO.println (Lean.toJson msg).compress
