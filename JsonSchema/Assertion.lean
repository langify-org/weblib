import JsonSchema.Equality

namespace JsonSchema

/-- Validation §6.1.1. An integer is a number with zero fractional part. -/
inductive Kind where
  | null | boolean | number | integer | string | array | object
  deriving DecidableEq

def Kind.accepts : Kind → Value → Prop
  | .integer, .num x => x.den = 1
  | .null, .null | .boolean, .boolean _ | .number, .num _
  | .string, .str _ | .array, .arr _ | .object, .obj _ => True
  | _, _ => False

instance (k : Kind) (v : Value) : Decidable (k.accepts v) := by
  cases k <;> cases v <;> unfold Kind.accepts <;> infer_instance

/-- Validation §6. Checks that need no recursive evaluation. -/
inductive Assertion where
  | type (kind : Kind)
  | const (expected : Value)
  | enum (values : List Value)
  | minimum (n : Rat)
  | maximum (n : Rat)
  | exclusiveMinimum (n : Rat)
  | exclusiveMaximum (n : Rat)
  | multipleOf (n : Rat) (positive : 0 < n)
  | minLength (n : Nat)
  | maxLength (n : Nat)
  | minItems (n : Nat)
  | maxItems (n : Nat)
  | uniqueItems
  | minProperties (n : Nat)
  | maxProperties (n : Nat)
  | required (names : List String)

/-- Type-specific assertions hold vacuously on other kinds of instance.
For example, requiring a field does not require the instance to be an object. -/
def Assertion.Holds : Assertion → Value → Prop
  | .type k, v => k.accepts v
  | .const c, v => v.Equivalent c
  | .enum vs, v => ∃ candidate ∈ vs, v.Equivalent candidate
  | .minimum n, .num x => n ≤ x
  | .maximum n, .num x => x ≤ n
  | .exclusiveMinimum n, .num x => n < x
  | .exclusiveMaximum n, .num x => x < n
  | .multipleOf n _, .num x => (x / n).den = 1
  | .minLength n, .str s => n ≤ s.length
  | .maxLength n, .str s => s.length ≤ n
  | .minItems n, .arr xs => n ≤ xs.length
  | .maxItems n, .arr xs => xs.length ≤ n
  | .uniqueItems, .arr xs => (xs.map Value.canonical).Nodup
  | .minProperties n, .obj fields => n ≤ fields.length
  | .maxProperties n, .obj fields => fields.length ≤ n
  | .required names, .obj fields => ∀ name ∈ names, name ∈ fields.map Prod.fst
  | _, _ => True

instance (a : Assertion) (v : Value) : Decidable (a.Holds v) := by
  cases a <;> cases v <;> unfold Assertion.Holds <;> infer_instance

end JsonSchema
