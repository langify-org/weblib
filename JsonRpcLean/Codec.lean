import JsonRpcLean.Basic

namespace JsonRpc
open Lean

private def version := ("jsonrpc", Json.str "2.0")

def RequestId.encode : RequestId → Json
  | .string s => .str s
  | .number n => .num n
  | .null => .null

def RequestId.decode : Json → Option RequestId
  | .str s => some (.string s)
  | .num n => some (.number n)
  | .null => some .null
  | _ => none

def Codec.structured : Json → Option Json.Structured
  | .arr xs => some (.arr xs)
  | .obj kv => some (.obj kv)
  | _ => none

private def fields (c : Call) :=
  [version, ("method", Json.str c.method)] ++
    c.params.toList.map fun p => ("params", p.toJson)

def Message.encode : Message → Json
  | .request id c => Json.mkObj (("id", id.encode) :: fields c)
  | .notification c => Json.mkObj (fields c)

def Codec.text : Option Json → Option String
  | some (.str s) => some s
  | _ => none

def Codec.parameters : Option Json → Option (Option Json.Structured)
  | none => some none
  | some p => (structured p).map some

def Codec.envelope (c : Call) : Option Json → Option Message
  | none => some (.notification c)
  | some v => (RequestId.decode v).map (.request · c)

open Codec

def Message.decode (j : Json) : Option Message :=
  if text (member? j "jsonrpc") = some "2.0" then
    (text (member? j "method")).bind fun method =>
    (parameters (member? j "params")).bind fun params =>
    envelope ⟨method, params⟩ (member? j "id")
  else none

def Error.encode (e : Error) : Json :=
  Json.mkObj ([("code", .num ⟨e.code, 0⟩), ("message", .str e.message)] ++
    e.data.toList.map fun v => ("data", v))

/-- Strip only trailing zeroes. Never allocate a power of ten from an input exponent. -/
def Codec.unscale : Nat → Int → Option Int
  | 0, m => some m
  | e + 1, m =>
    if m = 0 then some 0
    else if m % 10 = 0 then unscale e (m / 10)
    else none

def Codec.integer : Option Json → Option Int
  | some (.num n) => unscale n.exponent n.mantissa
  | _ => none

def Error.decode (j : Json) : Option Error :=
  (integer (member? j "code")).bind fun code =>
  (text (member? j "message")).map fun message =>
  ⟨code, message, member? j "data"⟩

def Response.encode (r : Response) : Json :=
  Json.mkObj [version, ("id", r.id.encode), match r.outcome with
    | .success v => ("result", v)
    | .failure e => ("error", e.encode)]

def Codec.outcome : Option Json → Option Json → Option Outcome
  | some v, none => some (.success v)
  | none, some e => (Error.decode e).map .failure
  | _, _ => none

def Response.decode (j : Json) : Option Response :=
  if text (member? j "jsonrpc") = some "2.0" then
    ((member? j "id").bind RequestId.decode).bind fun id =>
    (Codec.outcome (member? j "result") (member? j "error")).map fun result => ⟨id, result⟩
  else none

end JsonRpc
