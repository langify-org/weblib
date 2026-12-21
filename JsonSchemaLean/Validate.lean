import JsonSchema

namespace JsonSchema.Schema

/-- Evaluate a normalized schema. Conjunction, disjunction, and conditionals
short-circuit. Counting uses positions rather than sets of subschemas. -/
def validate : Schema → Value → Bool
  | .assertion a, v => decide (a.Holds v)
  | .allOf ss, v => ss.all fun s => s.validate v
  | .anyOf ss, v => ss.any fun s => s.validate v
  | .oneOf ss, v => (ss.attach.countP fun s => s.val.validate v) == 1
  | .not s, v => !s.validate v
  | .conditional c yes no, v => if c.validate v then yes.validate v else no.validate v
  | .property k s, .obj fields => (fields.lookup k).all fun x => s.validate x
  | .additionalProperties declared s, .obj fields =>
    fields.all fun p => declared.contains p.1 || s.validate p.2
  | .propertyNames s, .obj fields => fields.all fun p => s.validate (.str p.1)
  | .prefixItem i s, .arr xs => xs[i]?.all fun x => s.validate x
  | .items start s, .arr xs => (xs.drop start).all fun x => s.validate x
  | .contains s lo hi, .arr xs =>
    let n := xs.countP fun x => s.validate x
    decide (lo ≤ n) && hi.all fun bound => decide (n ≤ bound)
  | _, _ => true
termination_by s _ => sizeOf s
decreasing_by
  all_goals first | decreasing_tactic | (have := List.sizeOf_lt_of_mem s.property; simp; omega)

end JsonSchema.Schema
