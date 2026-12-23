import JsonSchema.Document.Syntax
import JsonSchema
import JsonSchemaDecide.Value

namespace JsonSchema
namespace Draft202012

/-- Resolve keywords whose meaning depends on adjacent keywords in this object. -/
private def adjacent (es : Entries) (key : String) (s : Schema) : Result Schema := do
  match key with
  | "not" => return .not s
  | "if" | "then" | "else" => return s
  | "propertyNames" => return .propertyNames s
  | "additionalProperties" =>
    return .additionalProperties ((es.named "properties").map Prod.fst) s
  | "items" => return .items (es.series "prefixItems").length s
  | "contains" =>
    let lo ← (es.data "minContains").mapM natural
    let hi ← (es.data "maxContains").mapM natural
    return .contains s (lo.getD 1) hi
  | _ => throw (.unsupported key)

private def assemble (parts : List (String × Schema)) : Schema :=
  let rules := parts.filterMap fun (key, s) =>
    if ["if", "then", "else"].contains key then none else some s
  match parts.lookup "if" with
  | none => .allOf rules
  | some c => .allOf (.conditional c ((parts.lookup "then").getD yes)
      ((parts.lookup "else").getD yes) :: rules)

/-- Lower the checked document only when the smaller language can express it.
An unsupported branch is reported even if the current instance would skip it. -/
def lower : Document → Result Schema
  | .boolean b => .ok (if b then yes else no)
  | .object es => do
    let parts ← es.attach.mapM fun p => do
      let key := p.val.1
      let rule : Result Schema := match _h : p.val.2 with
        | .check s => pure s
        | .data v => leaf key v
        | .child s => do adjacent es key (← lower s)
        | .series ss => do
          let subs ← ss.attach.mapM fun q => lower q.val
          match key with
          | "allOf" => return .allOf subs
          | "anyOf" => return .anyOf subs
          | "oneOf" => return .oneOf subs
          | "prefixItems" => return .allOf (subs.mapIdx Schema.prefixItem)
          | _ => throw (.unsupported key)
        | .named fs => do
          let combine ← match key with
            | "properties" => pure Schema.property
            | "dependentSchemas" => pure whenPresent
            | _ => throw (.unsupported key)
          let subs ← fs.attach.mapM fun q => do
            return combine q.val.1 (← (lower q.val.2).mapError (.member q.val.1))
          return .allOf subs
        | _ => throw (.unsupported key)
      return (key, ← rule.mapError (.member key))
    return assemble parts
termination_by d => sizeOf d
decreasing_by
  all_goals
    have parent := List.sizeOf_lt_of_mem p.property
    have sub := snd_lt p.val
    rw [_h] at sub
    first
    | (simp at *; omega)
    | (have := List.sizeOf_lt_of_mem q.property; have := snd_lt q.val; simp at *; omega)
    | (have := List.sizeOf_lt_of_mem q.property; simp at *; omega)

/-- The small compiler rejects all keys requiring a URI or regex engine.
Leave their lexical checks to the full document reader. -/
def compile (v : Value) : Result Schema :=
  (read ⟨fun _ => true, fun _ => true, fun _ => true, [], none⟩ v).bind lower

def ofJson (j : Lean.Json) : Except CompileError Schema := do
  compile (← (Value.ofJson j).mapError .resource)

end Draft202012
end JsonSchema
