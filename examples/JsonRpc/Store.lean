import JsonRpcServer

open Lean JsonRpc

/-- The cell lives for one document. A notification can change a later reply. -/
def store (cell : IO.Ref Json) : Handler IO := fun call => do
  match call.method, call.params with
  | "put", some (.arr #[value]) =>
    cell.set value
    return .ok .null
  | "get", none => return .ok (← cell.get)
  | "put", _ | "get", _ => return .error .invalidParams
  | _, _ => return .error .methodNotFound

def main : IO Unit := do
  let cell ← IO.mkRef Json.null
  let wire ← (← IO.getStdin).readToEnd
  if let some reply ← serveIO (store cell) wire then
    IO.println reply
