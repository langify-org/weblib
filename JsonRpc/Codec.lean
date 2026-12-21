import JsonRpc.Basic

namespace JsonRpc
open Lean

private def version := ("jsonrpc", Json.str "2.0")

private def field (j : Json) (key : String) := (j.getObjVal? key).toOption

def RequestId.encode : RequestId → Json
  | .string s => .str s
  | .number n => .num n
  | .null => .null

def RequestId.decode : Json → Option RequestId
  | .str s => some (.string s)
  | .num n => some (.number n)
  | .null => some .null
  | _ => none

private def structured : Json → Option Json.Structured
  | .arr xs => some (.arr xs)
  | .obj kv => some (.obj kv)
  | _ => none

private def fields (c : Call) :=
  [version, ("method", Json.str c.method)] ++
    c.params.toList.map fun p => ("params", p.toJson)

def Message.encode : Message → Json
  | .request id c => Json.mkObj (("id", id.encode) :: fields c)
  | .notification c => Json.mkObj (fields c)

def Message.decode (j : Json) : Option Message := do
  let some (.str "2.0") := field j "jsonrpc" | none
  let some (.str method) := field j "method" | none
  let params ← (field j "params").mapM structured
  let call := Call.mk method params
  match field j "id" with
  | none => return .notification call
  | some v => return .request (← RequestId.decode v) call

def Error.encode (e : Error) : Json :=
  Json.mkObj ([("code", .num ⟨e.code, 0⟩), ("message", .str e.message)] ++
    e.data.toList.map fun v => ("data", v))

def Error.decode (j : Json) : Option Error := do
  let some (.num ⟨code, 0⟩) := field j "code" | none
  let some (.str message) := field j "message" | none
  return ⟨code, message, field j "data"⟩

def Response.encode (r : Response) : Json :=
  Json.mkObj [version, ("id", r.id.encode), match r.outcome with
    | .success v => ("result", v)
    | .failure e => ("error", e.encode)]

def Response.decode (j : Json) : Option Response := do
  let some (.str "2.0") := field j "jsonrpc" | none
  let id ← RequestId.decode (← field j "id")
  match field j "result", field j "error" with
  | some v, none => return ⟨id, .success v⟩
  | none, some e => return ⟨id, .failure (← Error.decode e)⟩
  | _, _ => none

end JsonRpc
