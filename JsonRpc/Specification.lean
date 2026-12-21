import JsonRpc.Basic

namespace JsonRpc.Spec
open Lean

def identifier : RequestId → Json
  | .string s => .str s
  | .number n => .num n
  | .null => .null

def call (j : Json) (c : Call) : Prop :=
  member? j "jsonrpc" = some (.str "2.0") ∧
  member? j "method" = some (.str c.method) ∧
  member? j "params" = c.params.map Json.Structured.toJson

/-- §4. A notification omits the ID entirely. -/
def message (j : Json) : Message → Prop
  | .request id c => call j c ∧ member? j "id" = some (identifier id)
  | .notification c => call j c ∧ member? j "id" = none

/-- §5.1. The decimal denotes an integer exactly when its scale divides the mantissa. -/
def integer (v : Option Json) (k : Int) : Prop :=
  ∃ n : JsonNumber, v = some (.num n) ∧ n.mantissa = k * 10 ^ n.exponent

def error (j : Json) (e : Error) : Prop :=
  integer (member? j "code") e.code ∧
  member? j "message" = some (.str e.message) ∧
  member? j "data" = e.data

/-- §5. Exactly one of result and error may be present. -/
def response (j : Json) (r : Response) : Prop :=
  member? j "jsonrpc" = some (.str "2.0") ∧
  member? j "id" = some (identifier r.id) ∧
  match r.outcome with
  | .success v => member? j "result" = some v ∧ member? j "error" = none
  | .failure e => member? j "result" = none ∧ ∃ v, member? j "error" = some v ∧ error v e

/-- A compact JSON document. Container rules check every nested value.
Lean supplies string escaping and integer digits. -/
inductive Printed : Json → String → Prop where
  | null : Printed .null "null"
  | yes : Printed (.bool true) "true"
  | no : Printed (.bool false) "false"
  | int (m : Int) : Printed (.num ⟨m, 0⟩) (toString m)
  | decimal (m : Int) (e : Nat) :
      Printed (.num ⟨m, e + 1⟩) (toString m ++ "e-" ++ toString (e + 1))
  | str (s : String) : Printed (.str s) (Json.renderString s)
  | arr (xs : Array Json) (f : Json → String) (each : ∀ x ∈ xs, Printed x (f x)) :
      Printed (.arr xs) ("[" ++ String.intercalate "," (xs.toList.map f) ++ "]")
  | obj (kv : Std.TreeMap.Raw String Json) (f : Json → String)
      (each : ∀ p ∈ kv.toList, Printed p.2 (f p.2)) :
      Printed (.obj kv) ("{" ++ String.intercalate "," (kv.toList.map fun p =>
        Json.renderString p.1 ++ ":" ++ f p.2) ++ "}")

end JsonRpc.Spec
