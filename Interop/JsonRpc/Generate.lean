import WeblibInterop

open Lean Interop

private def request : IO Json := do
  let op ← pick #["get", "put", "rpc.put", "bad params", "invalid"]
  if op == "invalid" then
    return ← pick #[.null, .arr #[], toJson 0, .mkObj [],
      .mkObj [("jsonrpc", .str "2.0"), ("method", .str "get"), ("id", .bool true)]]
  let method := if op == "bad params" then "get" else op
  let mut req := Json.mkObj [("jsonrpc", .str "2.0"), ("method", .str method)]
  if (← IO.rand 0 2) != 0 then
    req := req.setObjVal! "id" (← pick #[.null, toJson 0, toJson 1, toJson 1, .str "1", .str "🌱"])
  if op == "bad params" then return req.setObjVal! "params" (.mkObj [])
  if op == "put" || op == "rpc.put" then
    let val ← pick #[Json.null, .bool false, toJson (← IO.rand 0 999), .mkObj [("x", .arr #[.str "🌱"])]]
    req := req.setObjVal! "params" (.arr #[val])
  return req

private def batch : IO (Array Json) := do
  (Array.range (← IO.rand 1 24)).mapM fun _ => request

def main : IO Unit :=
  check "JSON-RPC batches" "Interop/JsonRpc/store.mjs" 48 batch .arr 1
