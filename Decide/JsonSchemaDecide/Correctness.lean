import JsonSchemaDecide.Validate

namespace JsonSchema.Schema

private theorem count_correct {xs : List α} {test : α → Bool} {p : α → Prop}
    (h : ∀ x ∈ xs, test x = true ↔ p x) :
    xs.countP test = tally (xs.map p) := by
  unfold tally
  rw [List.countP_map]
  apply List.countP_congr
  intro x hx
  simpa using h x hx

/-- Soundness and completeness for every normalized schema and instance. -/
theorem validate_iff (s : Schema) (v : Value) :
    s.validate v = true ↔ s.Satisfies v := by
  cases s with
  | assertion a => simp [validate, Satisfies]
  | allOf ss =>
    simp only [validate, Satisfies, List.all_eq_true]
    exact forall_congr' fun t => forall_congr' fun _ => validate_iff t v
  | anyOf ss =>
    simp only [validate, Satisfies, List.any_eq_true, ← exists_prop]
    exact exists_congr fun t => exists_congr fun _ => validate_iff t v
  | oneOf ss =>
    have count := count_correct (xs := ss) (test := fun t => t.validate v)
      (p := fun t => t.Satisfies v) fun t _ => validate_iff t v
    simp [validate, Satisfies, List.countP_attach (p := fun t : Schema => t.validate v), count]
  | not t =>
    simp [validate, Satisfies, ← validate_iff t v]
  | conditional c yes no =>
    by_cases h : c.validate v = true
    · simp [validate, Satisfies, h, (validate_iff c v).mp h, validate_iff yes v]
    · simp [validate, Satisfies, h, mt (validate_iff c v).mpr h, validate_iff no v]
  | property k t | prefixItem k t =>
    cases v <;> simp [validate, Satisfies, Option.all_eq_true, Option.mem_def, validate_iff t]
  | additionalProperties keys t =>
    cases v <;> simp [validate, Satisfies, validate_iff t]
    grind
  | propertyNames t | items _ t =>
    cases v <;> simp [validate, Satisfies, validate_iff t]
  | contains t lo hi =>
    have count (xs : List Value) := count_correct (xs := xs) (test := t.validate)
      (p := t.Satisfies) fun x _ => validate_iff t x
    cases v <;> simp [validate, Satisfies, count, Option.all_eq_true, Option.mem_def]
termination_by sizeOf s

/-- The reference decision meets the public validator contract. -/
theorem validate_conforms : JsonSchema.Conforms validate := validate_iff

/-- Validation respects JSON instance equality at every depth. -/
theorem validate_congr (s : Schema) {v w : Value} (h : v.Equivalent w) :
    s.validate v = s.validate w :=
  validate_conforms.congr s h

/-- A successful check returns the original instance together with its proof. -/
def check (s : Schema) (v : Value) : Option s.Valid :=
  if h : s.validate v then some ⟨v, (s.validate_iff v).mp h⟩ else none

theorem check_iff (s : Schema) (v : Value) :
    (s.check v).isSome = true ↔ s.Satisfies v := by
  simp [check, ← validate_iff]

end JsonSchema.Schema
