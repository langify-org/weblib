import JsonText
import JsonSchema.Conformance

namespace JsonSchema

/-- One policy for JSON Schema Core §4.2.1. Require Unicode scalar strings and
unique names throughout. Keep exact decimals and preserve member order here.
This mathematical interpretation imposes no resource limits. -/
def fromTree : JsonText.Value → Option Value
  | .null => some .null
  | .boolean b => some (.boolean b)
  | .num n => some (.num n.exactValue)
  | .str s => Value.str <$> s.decode
  | .arr xs => Value.arr <$> xs.mapM fromTree
  | .obj fs =>
    if (fs.map Prod.fst).Nodup then
      Value.obj <$> fs.mapM fun p => do return (← p.1.decode, ← fromTree p.2)
    else none
termination_by t => sizeOf t
decreasing_by
  all_goals first | decreasing_tactic |
    (have := List.sizeOf_lt_of_mem (by assumption : p ∈ fs); cases p; simp at *; omega)

private theorem mapM_defined {f : α → Option β} {xs : List α} :
    (xs.mapM f).isSome ↔ ∀ x ∈ xs, (f x).isSome := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapM_cons, List.forall_mem_cons, ← ih]
    cases f x <;> cases xs.mapM f <;> simp

private theorem field_defined (p : JsonText.Units × JsonText.Value) :
    (do return (← p.1.decode, ← fromTree p.2) : Option (String × Value)).isSome ↔
      (∃ t, JsonText.Units.encode t = p.1) ∧ (fromTree p.2).isSome := by
  simp only [Option.isSome_iff_exists, ← JsonText.Units.decode_iff]
  cases p.1.decode <;> cases fromTree p.2 <;> simp

/-- The two restrictions are necessary and sufficient, even in nested values. -/
theorem fromTree_defined (t : JsonText.Value) :
    (fromTree t).isSome ↔ t.UniqueNames ∧ t.ScalarStrings := by
  cases t <;> simp only [fromTree, JsonText.Value.UniqueNames, JsonText.Value.ScalarStrings]
  case arr xs =>
    rw [Option.map_eq_map, Option.isSome_map, mapM_defined]
    have ih (v) (h : v ∈ xs) := fromTree_defined v
    simp +contextual only [ih, forall_and]
  case obj fs =>
    split
    · rw [Option.map_eq_map, Option.isSome_map, mapM_defined]
      have ih (p) (h : p ∈ fs) := fromTree_defined p.2
      simp +contextual only [field_defined, ih, forall_and]
      simp only [*, true_and, and_left_comm]
    · simp [*]
  all_goals simp [Option.isSome_iff_exists, JsonText.Units.decode_iff]
termination_by sizeOf t
decreasing_by
  all_goals first | decreasing_tactic |
    (have := List.sizeOf_lt_of_mem h; cases p; simp at *; omega)

/-- Relate an entire JSON text to its instance before applying any schema. -/
def InstanceOf (text : String) (v : Value) : Prop :=
  ∃ tree, JsonText.Text text tree ∧ fromTree tree = some v

theorem InstanceOf.unique (a : InstanceOf s v) (b : InstanceOf s w) : v = w := by
  obtain ⟨_, p, hp⟩ := a
  obtain ⟨_, q, hq⟩ := b
  obtain rfl := p.unique q
  exact Option.some.inj (hp.symm.trans hq)

theorem instance_iff (h : JsonText.Text s t) :
    (∃ v, InstanceOf s v) ↔ t.UniqueNames ∧ t.ScalarStrings := by
  rw [← fromTree_defined, Option.isSome_iff_exists]
  constructor
  · rintro ⟨v, _, p, q⟩
    obtain rfl := h.unique p
    exact ⟨v, q⟩
  · rintro ⟨v, p⟩
    exact ⟨v, t, h, p⟩

/-- Validation of a text includes successful interpretation. -/
def Schema.AcceptsText (schema : Schema) (s : String) : Prop :=
  ∃ v, InstanceOf s v ∧ schema.Satisfies v

theorem InstanceOf.accepts (h : InstanceOf s v) (schema : Schema) :
    schema.AcceptsText s ↔ schema.Satisfies v := by
  constructor
  · rintro ⟨w, p, q⟩
    exact h.unique p ▸ q
  · exact fun p => ⟨v, h, p⟩

/-- Among texts that denote instances, the entire observable difference is
captured by JSON Schema instance equality. -/
theorem InstanceOf.equivalent_iff (a : InstanceOf s v) (b : InstanceOf t w) :
    v.Equivalent w ↔ ∀ schema : Schema, schema.AcceptsText s ↔ schema.AcceptsText t := by
  simp only [a.accepts, b.accepts, Value.equivalent_iff]

/-- Connect any exact parser to the chosen instance interpretation. -/
theorem instanceOf_iff {parse} (p : JsonText.ExactParser parse) :
    InstanceOf s v ↔ (parse s).bind fromTree = some v := by
  simp only [InstanceOf, Option.bind_eq_some_iff, p s]

/-- Composition keeps an absent instance distinct from a negative verdict.
Neither the parser nor the validator is fixed by this theorem. -/
theorem acceptsText_iff {parse test} {schema : Schema} (p : JsonText.ExactParser parse) (q : Conforms test) :
    schema.AcceptsText s ↔ ((parse s).bind fromTree).map (test schema) = some true := by
  simp only [Schema.AcceptsText, instanceOf_iff p, Option.map_eq_some_iff, q schema]

end JsonSchema
