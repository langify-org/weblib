import JsonText.Grammar

namespace JsonText.Value

/-- §4. The recommendation applies at every depth. Compare names after
unescaping, before any conversion to a map. -/
def UniqueNames : Value → Prop
  | .obj fs => (fs.map Prod.fst).Nodup ∧ ∀ p ∈ fs, p.2.UniqueNames
  | .arr xs => ∀ v ∈ xs, v.UniqueNames
  | _ => True
termination_by v => sizeOf v
decreasing_by
  all_goals first | decreasing_tactic |
    (have := List.sizeOf_lt_of_mem (by assumption : p ∈ fs); cases p; simp at *; omega)

/-- §8.2. Every name and string has a sequence of Unicode scalar values.
No restriction on number precision or object names is implied. -/
def ScalarStrings : Value → Prop
  | .str s => ∃ t, Units.encode t = s
  | .obj fs => ∀ p ∈ fs, (∃ t, Units.encode t = p.1) ∧ p.2.ScalarStrings
  | .arr xs => ∀ v ∈ xs, v.ScalarStrings
  | _ => True
termination_by v => sizeOf v
decreasing_by
  all_goals first | decreasing_tactic |
    (have := List.sizeOf_lt_of_mem (by assumption : p ∈ fs); cases p; simp at *; omega)

end JsonText.Value
