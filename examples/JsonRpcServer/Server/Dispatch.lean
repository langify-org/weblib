import JsonRpcServer.Server.Reply
import JsonRpcDecide.Codec
import JsonRpcServer.Wire.Render
import JsonRpcServer.Server.Method

namespace JsonRpc
open Lean

namespace Error
def parseError : Error := ⟨-32700, "Parse error", none⟩
def invalidRequest : Error := ⟨-32600, "Invalid Request", none⟩
def methodNotFound : Error := ⟨-32601, "Method not found", none⟩
def invalidParams : Error := ⟨-32602, "Invalid params", none⟩
def internalError : Error := ⟨-32603, "Internal error", none⟩
end Error

def Fault.toError : Fault → Error
  | .methodNotFound => .methodNotFound
  | .invalidParams => .invalidParams
  | .internalError => .internalError
  | .server e _ | .application e _ => e

def Outcome.ofResult : Result → Outcome
  | .ok v => .success v
  | .error f => .failure f.toError

def unidentified (e : Error) : Json :=
  (Response.mk .null (.failure e)).encode

variable {F : Type → Type} [Monad F] (invoke : Handler F)

namespace Server

def evaluate (c : Call) : F Outcome := do
  if c.method.startsWith "rpc." then return .failure .methodNotFound
  return .ofResult (← invoke c)

/-- Run notifications for their effects and discard their outcome. -/
def handle : (m : Request) → F (Reply m)
  | .withId _ c => evaluate invoke c
  | .notification c => do
    let _ ← evaluate invoke c
    return ()

def process (j : Json) : F (Option Json) := do
  let some m := Request.decode j | return some (unidentified .invalidRequest)
  return (respond m (← handle invoke m)).map Response.encode

/-- Tail-recursive, left-to-right. Only actual responses enter the accumulator. -/
def collect : List Json → List Json → F (List Json)
  | [], acc => pure acc.reverse
  | j :: js, acc => do
    let out ← process invoke j
    collect js (match out with | none => acc | some v => v :: acc)

def batch : List Json → F (Option Json)
  | [] => pure (some (unidentified .invalidRequest))
  | j :: js => do
    let replies ← collect invoke (j :: js) []
    return if replies.isEmpty then none else some (.arr replies.toArray)

end Server

/-- Process one parsed document. None means there is nothing to send. -/
def dispatch : Json → F (Option Json)
  | .arr xs => Server.batch invoke xs.toList
  | j => Server.process invoke j

/-- Serve one complete JSON document. A transport supplies framing and delivery. -/
def serve (wire : String) : F (Option String) := do
  let .ok j := Json.parse wire | return some (Wire.render (unidentified .parseError))
  return (← dispatch invoke j).map Wire.render

end JsonRpc
