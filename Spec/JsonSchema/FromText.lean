import JsonText
import JsonSchema.Conformance

namespace JsonSchema

/-- One policy for JSON Schema Core §4.2.1. Require Unicode scalar strings and
unique names throughout. Keep exact decimals and preserve member order here.
This mathematical interpretation imposes no resource limits. -/
def model : JsonText.Model Value :=
  ⟨.null, .boolean, fun n => .num n.exactValue, .str, .arr, .obj⟩

abbrev fromTree := model.interpret

theorem fromTree_defined (t : JsonText.Value) :
    (fromTree t).isSome ↔ t.UniqueNames ∧ t.ScalarStrings := model.defined t

def InstanceOf := model.Denotes

theorem InstanceOf.unique (a : InstanceOf s v) (b : InstanceOf s w) : v = w :=
  JsonText.Model.Denotes.unique a b

theorem instance_iff (h : JsonText.Text s t) :
    (∃ v, InstanceOf s v) ↔ t.UniqueNames ∧ t.ScalarStrings := model.denotes_iff h

/-- The JSON Schema number model also contains non-terminating rationals.
Precisely the finite decimals have a JSON text witness. -/
theorem number_instance_iff (q : Rat) :
    (∃ s, InstanceOf s (.num q)) ↔ ∃ m : Int, ∃ k : Nat, (m : Rat) / 10 ^ k = q := by
  rw [InstanceOf, JsonText.Model.representable_iff, ← JsonText.Number.exactValue_iff]
  constructor
  · rintro ⟨t, h⟩
    cases t <;> simp [model, JsonText.Model.interpret, Option.map_eq_some_iff] at h
    exact ⟨_, h⟩
  · rintro ⟨n, rfl⟩
    exact ⟨.num n, by rw [JsonText.Model.interpret]; rfl⟩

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

/-- On arbitrary input texts, agreement on singletons already gives agreement
on every normalized schema. This includes texts outside the instance profile. -/
theorem acceptsText_iff_const {s t : String} :
    (∀ schema : Schema, schema.AcceptsText s ↔ schema.AcceptsText t) ↔
    (∀ v : Value, (Schema.assertion (.const v)).AcceptsText s ↔
                  (Schema.assertion (.const v)).AcceptsText t) := by
  constructor
  · exact fun h v => h (.assertion (.const v))
  · intro same schema
    have transfer {a b : String}
        (h : ∀ v : Value, (Schema.assertion (.const v)).AcceptsText a →
                          (Schema.assertion (.const v)).AcceptsText b) :
        schema.AcceptsText a → schema.AcceptsText b := by
      rintro ⟨v, hv, ok⟩
      obtain ⟨w, hw, eq⟩ := h v ⟨v, hv, by simp [Schema.Satisfies, Assertion.Holds, Value.Equivalent]⟩
      simp only [Schema.Satisfies, Assertion.Holds] at eq
      exact ⟨w, hw, (schema.satisfies_congr eq).mpr ok⟩
    exact ⟨transfer (fun v => (same v).mp), transfer (fun v => (same v).mpr)⟩

/-- Connect any exact parser to the chosen instance interpretation. -/
theorem instanceOf_iff {parse} (p : JsonText.ExactParser parse) :
    InstanceOf s v ↔ (parse s).bind fromTree = some v := by
  simp only [InstanceOf, JsonText.Model.Denotes, fromTree, Option.bind_eq_some_iff, p s]

/-- Composition keeps an absent instance distinct from a negative verdict.
Neither the parser nor the validator is fixed by this theorem. -/
theorem acceptsText_iff {parse test} {schema : Schema} (p : JsonText.ExactParser parse) (q : Conforms test) :
    schema.AcceptsText s ↔ ((parse s).bind fromTree).map (test schema) = some true := by
  simp only [Schema.AcceptsText, instanceOf_iff p, Option.map_eq_some_iff, q schema]

end JsonSchema
