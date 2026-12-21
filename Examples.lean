import JsonRpc

open Lean JsonRpc

/-- A tiny service that returns the method name. -/
def handle : (m : Message) → Reply m
  | .request _ call => .success (.str call.method)
  | .notification _ => ()

def run (wire : String) : Except String (Option String) := do
  let some m := Message.decode (← Json.parse wire) | throw "invalid request"
  return (respond m (handle m)).map fun r => r.encode.compress

def main : IO Unit := do
  let notification ← IO.ofExcept <| run r#"{"jsonrpc":"2.0","method":"ping"}"#
  unless notification.isNone do throw <| IO.userError "unexpected reply"
  let some wire ← IO.ofExcept <| run r#"{"jsonrpc":"2.0","method":"ping","id":null}"#
    | throw <| IO.userError "missing reply"
  let some ⟨.null, .success (.str "ping")⟩ := Response.decode (← IO.ofExcept (Json.parse wire))
    | throw <| IO.userError "unexpected response"
  IO.println wire

private def message (s : String) := (Json.parse s).toOption.bind Message.decode
private def response (s : String) := (Json.parse s).toOption.bind Response.decode

#guard (message r#"{"jsonrpc":"1.0","method":"ping"}"#).isNone
#guard (message r#"{"jsonrpc":"2.0","method":"ping","params":null}"#).isNone
#guard (message r#"{"jsonrpc":"2.0","method":"ping","id":false}"#).isNone
#guard (response r#"{"jsonrpc":"2.0","id":1,"result":null,"error":{"code":1,"message":"oops"}}"#).isNone
#guard (response r#"{"jsonrpc":"2.0","id":1}"#).isNone
#guard match response r#"{"jsonrpc":"2.0","id":"x","result":null}"# with
  | some ⟨.string "x", .success .null⟩ => true
  | _ => false
#guard match response r#"{"jsonrpc":"2.0","id":1,"error":{"code":-32601,"message":"Method not found","data":null}}"# with
  | some ⟨.number _, .failure ⟨-32601, _, some .null⟩⟩ => true
  | _ => false
