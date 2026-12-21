import JsonSchema.Schema

/-! Project a checked member without running the validator again. -/
namespace JsonSchema

def Value.lookup (v : Value) (name : String) : Option Value :=
  match v with
  | .obj fields => fields.lookup name
  | _ => none

namespace Schema

/-- An object in which each listed property is required. Extra properties
are allowed by default. This is a combination of existing keywords. -/
def requiredObject (properties : List (String × Schema)) (additional : Schema := .allOf []) :
    Schema :=
  let names := properties.map Prod.fst
  .allOf (.assertion (.type .object) ::
    .assertion (.required names) ::
    .additionalProperties names additional ::
    properties.map fun p => .property p.1 p.2)

namespace Valid

variable {properties : List (String × Schema)} {additional : Schema}
    (v : (requiredObject properties additional).Valid)
    (name : String) (s : Schema) (declared : (name, s) ∈ properties)

include declared in
theorem hasField :
    (v.val.lookup name).isSome ∧ ∀ x ∈ v.val.lookup name, s.Satisfies x := by
  obtain ⟨v, h⟩ := v
  cases v <;> simp only [requiredObject, Satisfies, List.forall_mem_cons, List.forall_mem_map,
    Assertion.Holds, Kind.accepts, Value.lookup, false_and, true_and] at h ⊢
  case obj fields =>
    refine ⟨?_, h.2.2 (name, s) declared⟩
    have mem := h.1 (name, s) declared
    obtain ⟨p, hp, eq⟩ := List.mem_map.mp mem
    exact List.lookup_isSome_iff.mpr ⟨p, hp, beq_iff_eq.mpr eq.symm⟩

/-- Read a required member and carry its subschema proof into the next call. -/
def field : s.Valid :=
  let h := v.hasField name s declared
  ⟨(v.val.lookup name).get h.1, h.2 _ (Option.get_mem h.1)⟩

theorem lookup_field :
    v.val.lookup name = some (v.field name s declared).val :=
  (Option.some_get (v.hasField name s declared).1).symm

end Valid
end Schema
end JsonSchema
