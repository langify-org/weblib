import JsonSchemaDecide

/-!
Read one JSON document per line: {"schema":..., "instances":[...]}.
Compile once per line. An unsupported schema never produces validity results.
-/
open Lean JsonSchema

private def diagnostic : CompileError → Json
  | .invalid why => Json.mkObj [("invalid", .str why)]
  | .unsupported feature => Json.mkObj [("unsupported", .str feature)]
  | .resource why => Json.mkObj [("resource", .str why)]
  | .member key reason => Json.mkObj [("member", .str key), ("cause", diagnostic reason)]

def run (line : String) : Except String Json := do
  let doc ← Json.parse line
  let raw ← doc.getObjVal? "schema"
  let instances ← (← doc.getObjVal? "instances").getArr?
  match Draft202012.ofJson raw with
  | .error e => return Json.mkObj [("error", diagnostic e)]
  | .ok schema =>
    let answers ← instances.mapM fun j => do
      return Json.bool (schema.validate (← Value.ofJson j))
    return Json.mkObj [("valid", .arr answers)]

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match run line with
    | .ok result => IO.println result.compress
    | .error why => IO.println (Json.mkObj [("error", .str why)]).compress
