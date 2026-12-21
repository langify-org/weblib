import JsonSchema.Schema

/-! Instance equality must be respected by every schema, even when a reordered
object is a subtree of an array or the value of a property. -/
namespace JsonSchema

theorem Assertion.holds_canonical (a : Assertion) (v : Value) :
    a.Holds v.canonical ↔ a.Holds v := by
  cases a with
  | const | enum => simp [Holds, Value.Equivalent]
  | uniqueItems =>
    cases v <;> simp [Holds, Value.canonical, List.map_map, Function.comp_def]
  | type k => cases v <;> cases k <;> simp [Holds, Value.canonical, Kind.accepts]
  | required => cases v <;> simp [Holds, Value.canonical] <;> grind
  | _ => cases v <;> simp [Holds, Value.canonical]

namespace Schema

theorem satisfies_canonical (s : Schema) (v : Value) :
    s.Satisfies v.canonical ↔ s.Satisfies v := by
  cases s with
  | assertion a => simp [Satisfies, Assertion.holds_canonical]
  | allOf ss =>
    simp only [Satisfies]
    exact forall_congr' fun t => forall_congr' fun _ => satisfies_canonical t v
  | anyOf ss =>
    simp only [Satisfies]
    exact exists_congr fun t => exists_congr fun _ => satisfies_canonical t v
  | oneOf ss =>
    have h : ss.map (fun t => t.Satisfies v.canonical) = ss.map (fun t => t.Satisfies v) :=
      List.map_congr_left fun t _ => propext (satisfies_canonical t v)
    simp only [Satisfies, h]
  | not t => simp only [Satisfies, satisfies_canonical t v]
  | conditional c y n =>
    simp only [Satisfies, satisfies_canonical c v, satisfies_canonical y v, satisfies_canonical n v]
  | property k t | prefixItem k t =>
    cases v <;> simp [Value.canonical, Satisfies, Value.lookup_canonical, Option.mem_def,
      Option.map_eq_some_iff, satisfies_canonical t]
  | propertyNames t =>
    cases v <;> simp only [Value.canonical, Satisfies, List.mem_mergeSort, List.forall_mem_map]
  | additionalProperties _ t | items _ t =>
    cases v <;> simp only [Value.canonical, Satisfies, ← List.map_drop, List.mem_mergeSort,
      List.forall_mem_map, satisfies_canonical t]
  | contains t lo hi =>
    cases v <;> simp [Value.canonical, Satisfies, List.map_map, Function.comp_def,
      satisfies_canonical t]
termination_by sizeOf s

/-- Core §4.2.2. Equivalent instances satisfy the same schemas. -/
theorem satisfies_congr (s : Schema) {v w : Value} (h : v.Equivalent w) :
    s.Satisfies v ↔ s.Satisfies w := by
  rw [← s.satisfies_canonical v, ← s.satisfies_canonical w, show v.canonical = w.canonical from h]

end Schema

/-- Two instances are equal exactly when no schema can distinguish them.
The singleton test `const` already suffices to separate distinct values. -/
theorem Value.equivalent_iff {v w : Value} :
    v.Equivalent w ↔ ∀ s : Schema, s.Satisfies v ↔ s.Satisfies w := by
  refine ⟨fun h s => s.satisfies_congr h, fun h => ?_⟩
  have test := h (.assertion (.const w))
  simp only [Schema.Satisfies, Assertion.Holds] at test
  exact test.mpr rfl

end JsonSchema
