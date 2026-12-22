import Lean.Data.Json

/-! Inventory order is editorial. Preserve it for sections, operations, targets
and hit tables. Use Lean's scalar parser and FromJson for typed records. -/
open Lean System
namespace Progress

abbrev Rows (α : Type) := List (String × α)
abbrev Check := Except String

def check (ok : Bool) (message : String) : Check Unit :=
  unless ok do throw message

def ensure (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw <| IO.userError message

inductive Ordered where
  | obj (fields : List (String × Ordered))
  | arr (values : List Ordered)
  | scalar (value : Json)
  deriving Inhabited

namespace Ordered
open Std.Internal.Parsec Std.Internal.Parsec.String

private partial def parseValue (depth : Nat) : Parser Ordered := do
  if depth == 0 then fail "JSON too deeply nested"
  match ← peek! with
  | '{' =>
    skip; ws
    let mut seen : Std.HashSet String := ∅
    let mut fields := #[]
    if (← peek!) != '}' then
      repeat
        skipString "\""
        let key ← Json.Parser.str
        if seen.contains key then fail s!"duplicate JSON key {key}"
        seen := seen.insert key
        ws; skipString ":"; ws
        fields := fields.push (key, ← parseValue (depth - 1))
        if (← peek!) != ',' then break
        skip; ws
    skipString "}"; ws
    return .obj fields.toList
  | '[' =>
    skip; ws
    let mut values := #[]
    if (← peek!) != ']' then
      repeat
        values := values.push (← parseValue (depth - 1))
        if (← peek!) != ',' then break
        skip; ws
    skipString "]"; ws
    return .arr values.toList
  | _ => return .scalar (← Json.Parser.anyCore depth)

def parse (text : String) : Check Ordered :=
  Parser.run (ws *> parseValue Json.Parser.maxDepth <* eof) text

def read (path : FilePath) : IO Ordered := do
  IO.ofExcept <| (parse (← IO.FS.readFile path)).mapError (s!"{path}: {·}")

partial def json : Ordered → Json
  | .obj fields => Json.mkObj (fields.map fun (k, v) => (k, v.json))
  | .arr values => .arr (values.toArray.map json)
  | .scalar value => value

def decode [FromJson α] (v : Ordered) : Check α := fromJson? v.json

def fields : Ordered → Check (Rows Ordered)
  | .obj rows => pure rows
  | _ => throw "expected a JSON object"

def get (v : Ordered) (key : String) : Check Ordered := do
  let some x := (← v.fields).lookup key | throw s!"missing field {key}"
  return x

def readAs [FromJson α] (v : Ordered) (key : String) : Check α := do
  (← v.get key).decode

def optional [FromJson α] (v : Ordered) (key : String) (fallback : α) : Check α := do
  let some x := (← v.fields).lookup key | return fallback
  x.decode

def rows (v : Ordered) (f : Ordered → Check α) : Check (Rows α) := do
  (← v.fields).mapM fun (k, x) => do
    return (k, ← (f x).mapError (s!"{k}: {·}"))

def table (v : Ordered) (key : String) (f : Ordered → Check α) (required := true) : Check (Rows α) := do
  let some x := (← v.fields).lookup key
    | if required then throw s!"missing field {key}" else return []
  x.rows f

/-- Reject extra fields and distinguish omitted optional fields from explicit nulls. -/
def schema (v : Ordered) (required optional : List String) : Check Unit := do
  let fields ← v.fields
  for name in required do
    check (fields.lookup name).isSome s!"missing field {name}"
  for (name, value) in fields do
    if !required.contains name then
      check (optional.contains name) s!"unknown field {name}"
      if value matches .scalar .null then throw s!"unexpected null for {name}"

end Ordered

/-- Stable two-space JSON with one element per line, including short arrays. -/
partial def pretty (value : Json) (indent := "") : String := Id.run do
  let next := indent ++ "  "
  let block := fun (left right : String) (items : List String) =>
    if items.isEmpty then left ++ right
    else left ++ "\n" ++ next ++ (",\n" ++ next).intercalate items ++ "\n" ++ indent ++ right
  match value with
  | .obj fields => return block "{" "}" <| fields.toList.map fun (k, v) => (toJson k).compress ++ ": " ++ pretty v next
  | .arr items => return block "[" "]" (items.toList.map (pretty · next))
  | _ => return value.compress

end Progress
