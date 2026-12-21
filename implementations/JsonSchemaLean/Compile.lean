import JsonSchema
import JsonSchemaLean.Value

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

private abbrev Fields := List (String × Value)
private abbrev Result := Except CompileError

private def yes := Schema.allOf []
private def no := Schema.anyOf []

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

private def natural : Value → Result Nat
  | .num n => do
    unless n.den == 1 && n.num ≥ 0 do throw (.invalid "expected a nonnegative integer")
    return n.num.toNat
  | _ => .error (.invalid "expected a nonnegative integer")

private def number : Value → Result Rat
  | .num n => .ok n
  | _ => .error (.invalid "expected a number")

private def whenPresent (key : String) (s : Schema) : Schema :=
  .conditional (.allOf [.assertion (.type .object), .assertion (.required [key])]) s yes

/-- Assertion keywords and annotations. A nonempty type array is a disjunction.
Defaults and examples are data, never subschemas. -/
private def leaf (key : String) (v : Value) : Result Schema := do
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

/-- Resolve keywords whose meaning depends on adjacent keywords in this object. -/
private def adjacent (fields : Fields) (key : String) (s : Schema) : Result Schema := do
  match key with
  | "not" => return .not s
  | "propertyNames" => return .propertyNames s
  | "additionalProperties" =>
    let declared := match fields.lookup "properties" with
      | some (.obj ps) => ps.map Prod.fst
      | _ => []
    return .additionalProperties declared s
  | "items" =>
    let start := match fields.lookup "prefixItems" with
      | some (.arr xs) => xs.length
      | _ => 0
    return .items start s
  | "contains" =>
    let lo ← (fields.lookup "minContains").mapM natural
    let hi ← (fields.lookup "maxContains").mapM natural
    return .contains s (lo.getD 1) hi
  | _ => return s

private def assemble (parts : List (String × Schema)) : Schema :=
  let rules := parts.filterMap fun (key, s) =>
    if ["if", "then", "else"].contains key then none else some s
  match parts.lookup "if" with
  | none => .allOf rules
  | some c => .allOf (.conditional c ((parts.lookup "then").getD yes)
      ((parts.lookup "else").getD yes) :: rules)

private theorem field_smaller (h : p ∈ (fields : Fields)) :
    sizeOf p.2 < sizeOf (Value.obj fields) := by
  cases p; have := List.sizeOf_lt_of_mem h; simp at *; omega

private theorem item_smaller (h : v ∈ (vs : List Value)) :
    sizeOf v < sizeOf (Value.arr vs) := by
  have := List.sizeOf_lt_of_mem h; simp; omega

/-- Which values within the keyword are themselves schemas? -/
private inductive Position where
  | single
  | array (combine : List Schema → Schema)
  | object (combine : String → Schema → Schema)
  | data

private def position : String → Position
  | "not" | "if" | "then" | "else" | "propertyNames"
  | "additionalProperties" | "items" | "contains" => .single
  | "allOf" => .array .allOf
  | "anyOf" => .array .anyOf
  | "oneOf" => .array .oneOf
  | "prefixItems" => .array fun ss => .allOf (ss.mapIdx Schema.prefixItem)
  | "properties" => .object .property
  | "dependentSchemas" => .object whenPresent
  | _ => .data

/-- Compile only schema positions. Unknown vocabulary is reported even in an
unselected branch. No reference lookup or network access takes place. -/
def compile : Value → Except CompileError Schema
  | .boolean b => .ok (if b then yes else no)
  | .obj fields => do
    let parts ← fields.mapM fun p => do
      let rule : Result Schema := match _eq : p with
        | (key, x) => do
          match position key with
          | .single => adjacent fields key (← compile x)
          | .array combine =>
            match _shape : x with
            | .arr vs => do
              if vs.isEmpty then throw (.invalid "expected a nonempty schema array")
              return combine (← vs.mapM fun v => compile v)
            | _ => throw (.invalid "expected an array of schemas")
          | .object combine =>
            match _shape : x with
            | .obj ps => do
              let ss ← ps.mapM fun q => do
                let sub ← (compile q.2).mapError (.member q.1)
                return combine q.1 sub
              return .allOf ss
            | _ => throw (.invalid "expected an object of schemas")
          | .data => leaf key x
      return (p.1, ← rule.mapError (.member p.1))
    return assemble parts
  | _ => .error (.invalid "expected an object or boolean schema")
termination_by v => sizeOf v
decreasing_by
  all_goals
    have parent := field_smaller (show p ∈ fields by assumption)
    subst p
    try subst x
    first
    | exact parent
    | exact Nat.lt_trans (item_smaller (by assumption)) parent
    | exact Nat.lt_trans (field_smaller (by assumption)) parent

def ofJson (j : Lean.Json) : Except CompileError Schema := do
  compile (← (Value.ofJson j).mapError .resource)

end Draft202012
end JsonSchema
