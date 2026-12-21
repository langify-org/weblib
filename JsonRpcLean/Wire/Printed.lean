import JsonRpc.Response

namespace JsonRpc.Wire
open Lean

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

end JsonRpc.Wire
