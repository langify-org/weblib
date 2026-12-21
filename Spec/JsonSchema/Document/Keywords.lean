import JsonSchema.Schema

namespace JsonSchema

/-- Compilation errors concern the schema. An instance failing a check is a
normal Boolean result, including when the entire schema is false. -/
inductive CompileError where
  | invalid (reason : String)
  | unsupported (feature : String)
  | resource (reason : String)
  | member (key : String) (cause : CompileError)
  deriving Repr

namespace Draft202012

def dialect := "https://json-schema.org/draft/2020-12/schema"

abbrev Fields := List (String × Value)
abbrev Result := Except CompileError

def yes := Schema.allOf []
def no := Schema.anyOf []

private def names : Value → Result (List String)
  | .arr vs => do
    let ns ← vs.mapM fun v => match v with
      | .str name => pure name
      | _ => throw (.invalid "expected a string")
    if ns.Nodup then return ns
    throw (.invalid "duplicate name")
  | _ => .error (.invalid "expected an array of strings")

private def kind : String → Result Schema
  | "null" => .ok (.assertion (.type .null))
  | "boolean" => .ok (.assertion (.type .boolean))
  | "number" => .ok (.assertion (.type .number))
  | "integer" => .ok (.assertion (.type .integer))
  | "string" => .ok (.assertion (.type .string))
  | "array" => .ok (.assertion (.type .array))
  | "object" => .ok (.assertion (.type .object))
  | name => .error (.invalid s!"unknown type {name}")

def natural : Value → Result Nat
  | .num n => do
    unless n.den == 1 && n.num ≥ 0 do throw (.invalid "expected a nonnegative integer")
    return n.num.toNat
  | _ => .error (.invalid "expected a nonnegative integer")

private def number : Value → Result Rat
  | .num n => .ok n
  | _ => .error (.invalid "expected a number")

def whenPresent (key : String) (s : Schema) : Schema :=
  .conditional (.allOf [.assertion (.type .object), .assertion (.required [key])]) s yes

/-- Assertion keywords and annotations. A nonempty type array is a disjunction.
Defaults and examples are data, never subschemas. -/
def leaf (key : String) (v : Value) : Result Schema := do
  match key, v with
  | "type", .str name => kind name
  | "type", _ =>
    let ns ← names v
    if ns.isEmpty then throw (.invalid "empty type array")
    return .anyOf (← ns.mapM kind)
  | "const", _ => return .assertion (.const v)
  | "enum", .arr vs => return .assertion (.enum vs)
  | "minimum", _ => return .assertion (.minimum (← number v))
  | "maximum", _ => return .assertion (.maximum (← number v))
  | "exclusiveMinimum", _ => return .assertion (.exclusiveMinimum (← number v))
  | "exclusiveMaximum", _ => return .assertion (.exclusiveMaximum (← number v))
  | "multipleOf", _ =>
    let n ← number v
    if h : 0 < n then return .assertion (.multipleOf n h)
    throw (.invalid "expected a positive number")
  | "minLength", _ => return .assertion (.minLength (← natural v))
  | "maxLength", _ => return .assertion (.maxLength (← natural v))
  | "minItems", _ => return .assertion (.minItems (← natural v))
  | "maxItems", _ => return .assertion (.maxItems (← natural v))
  | "minProperties", _ => return .assertion (.minProperties (← natural v))
  | "maxProperties", _ => return .assertion (.maxProperties (← natural v))
  | "uniqueItems", .boolean b => return if b then .assertion .uniqueItems else yes
  | "required", _ => return .assertion (.required (← names v))
  | "dependentRequired", .obj fields =>
    return .allOf (← fields.mapM fun (k, value) => do
      return whenPresent k (.assertion (.required (← (names value).mapError (.member k)))))
  | "minContains", _ | "maxContains", _ =>
    let _ ← natural v
    return yes
  | "$schema", .str uri =>
    if uri == dialect then return yes
    throw (.unsupported uri)
  | "default", _ | "examples", .arr _ | "readOnly", .boolean _
  | "writeOnly", .boolean _ | "deprecated", .boolean _
  | "$comment", .str _ | "title", .str _ | "description", .str _
  | "format", .str _ | "contentEncoding", .str _ | "contentMediaType", .str _ => return yes
  | _, _ =>
    if ["enum", "uniqueItems", "dependentRequired", "$schema", "examples", "readOnly",
        "writeOnly", "deprecated", "$comment", "title", "description", "format",
        "contentEncoding", "contentMediaType"].contains key then
      throw (.invalid "wrong keyword value")
    throw (.unsupported key)

theorem field_smaller (h : p ∈ (fields : Fields)) :
    sizeOf p.2 < sizeOf (Value.obj fields) := by
  cases p; have := List.sizeOf_lt_of_mem h; simp at *; omega

theorem item_smaller (h : v ∈ (vs : List Value)) :
    sizeOf v < sizeOf (Value.arr vs) := by
  have := List.sizeOf_lt_of_mem h; simp; omega

end Draft202012
end JsonSchema
