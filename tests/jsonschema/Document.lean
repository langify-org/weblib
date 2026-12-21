import Lean.Data.Json
import JsonTextLean
import JsonSchema.Document
import JsonSchemaLean.Correctness

/-! External comparison on published valid schemas. URI resolution and regex
search are finite tables supplied by the test harness, never expected verdicts. -/
open JsonSchema JsonSchema.Draft202012

private def strings (v : Value) : List String :=
  match v with
  | .arr xs => xs.filterMap fun x => match x with | .str s => some s | _ => none
  | _ => []

private def compareGroup (line : String) : Except String (List Bool) := do
  let some (.arr [schema, .arr instances, .obj resources, .arr uris, .arr patterns]) :=
    (JsonText.parse line).bind fromTree | throw "invalid fixture"
  let rules : Syntax := ⟨fun _ => true, fun _ => true, fun _ => true, resources⟩
  let decode := fun v => (read rules v).mapError (fun e => reprStr e)
  let resolve : Resolve := fun base ref =>
    uris.findSome? fun row => match strings row with
    | [b, r, uri, name] => if b == base && r == ref then some (uri, name) else none
    | _ => none
  let search := fun pattern subject =>
    patterns.any fun row => strings row == [pattern, subject]
  let remote ← resources.mapM fun (uri, raw) => do
    let doc ← decode raw
    let some index := discover resolve uri [(uri, "")] doc | throw "unresolved remote"
    return index
  let env : Environment := {
    resolve, search, test := Schema.validate,
    correct := Schema.validate_conforms, external := remote.flatten }
  let d ← decode schema
  instances.mapM fun v => do
    match Draft202012.run env "https://example.invalid/root" d v 128 with
    | .ok r => return r.success
    | .error .depth => throw "depth"
    | .error .invalidId => throw "invalid id"
    | .error .collision => throw "address collision"
    | .error (.unknownFormat name) => throw s!"unknown format {name}"
    | .error (.unresolved ref) => throw s!"unresolved {ref}"

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match compareGroup line with
    | .ok results => IO.println (Lean.toJson results).compress
    | .error msg => IO.println (Lean.toJson msg).compress
