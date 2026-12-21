import JsonSchema.Assertion

namespace JsonSchema

/-- Core §10. Normalized syntax for a reference-free fragment.
Adjacent keywords are resolved at the boundary of each schema object.
The empty conjunction and disjunction represent true and false. -/
inductive Schema where
  | assertion (a : Assertion)
  | allOf (schemas : List Schema)
  | anyOf (schemas : List Schema)
  | oneOf (schemas : List Schema)
  | not (schema : Schema)
  | conditional (condition yes no : Schema)
  | property (name : String) (schema : Schema)
  | additionalProperties (declared : List String) (schema : Schema)
  | propertyNames (schema : Schema)
  | prefixItem (index : Nat) (schema : Schema)
  | items (start : Nat) (schema : Schema)
  | contains (schema : Schema) (min : Nat) (max : Option Nat)

namespace Schema

open scoped Classical in
/-- Count positions, so even two equal alternatives count twice. -/
noncomputable def tally (ps : List Prop) := ps.countP fun p => decide p

/-- The meaning of a schema is a predicate on instances. -/
def Satisfies : Schema → Value → Prop
  | .assertion a, v => a.Holds v
  | .allOf ss, v => ∀ s ∈ ss, s.Satisfies v
  | .anyOf ss, v => ∃ s, ∃ _ : s ∈ ss, s.Satisfies v
  | .oneOf ss, v => tally (ss.map fun s => s.Satisfies v) = 1
  | .not s, v => ¬s.Satisfies v
  | .conditional c yes no, v =>
    (c.Satisfies v → yes.Satisfies v) ∧ (¬c.Satisfies v → no.Satisfies v)
  | .property name s, .obj fields => ∀ x ∈ fields.lookup name, s.Satisfies x
  | .additionalProperties declared s, .obj fields =>
    ∀ p ∈ fields, p.1 ∉ declared → s.Satisfies p.2
  | .propertyNames s, .obj fields => ∀ p ∈ fields, s.Satisfies (.str p.1)
  | .prefixItem i s, .arr xs => ∀ x ∈ xs[i]?, s.Satisfies x
  | .items start s, .arr xs => ∀ x ∈ xs.drop start, s.Satisfies x
  | .contains s lo hi, .arr xs =>
    let n := tally (xs.map fun x => s.Satisfies x)
    lo ≤ n ∧ ∀ bound ∈ hi, n ≤ bound
  | _, _ => True
termination_by s _ => sizeOf s

/-- A value that can cross an application boundary with its validation evidence. -/
abbrev Valid (s : Schema) := {v : Value // s.Satisfies v}

end Schema
end JsonSchema
