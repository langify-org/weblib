import JsonSchema.Document.Evaluation

/-!
# JSON Schema Draft 2020-12 documents

A schema and an instance are both JSON texts. The former has vocabulary
and resource scopes. The latter supplies the locations a schema can observe.
See `Describes`, `Judgment` and `Validates`.
-/
namespace JsonSchema.Draft202012

/-- A finite derivation. Stopping at a bound, an unavailable external
resource or a malformed schema does not establish either verdict. -/
def Evaluates (env : Environment) (uri : String) (d : Document) (v : Value) (r : Outcome) : Prop :=
  ∃ root index, prepare env uri d = .ok (root, index) ∧ Applies env index [] root v r

theorem evaluates_iff :
    Evaluates env uri d v r ↔ ∃ depth, run env uri d v depth = .ok r := by
  unfold Evaluates run
  cases prepare env uri d with
  | error => simp [Bind.bind, Except.bind]
  | ok pair =>
    obtain ⟨site, index⟩ := pair
    simp [Bind.bind, Except.bind, Applies.iff_evaluate, and_assoc]

theorem Evaluates.unique (a : Evaluates env uri d v r) (b : Evaluates env uri d v t) : r = t := by
  obtain ⟨n, h⟩ := evaluates_iff.mp a
  obtain ⟨m, k⟩ := evaluates_iff.mp b
  have x := run_stable (Nat.le_max_left n m) h
  have y := run_stable (Nat.le_max_right n m) k
  cases x.symm.trans y
  rfl

/-- A whole document and an instance, each interpreted through the same JSON model. -/
def Judgment (rules : Syntax) (env : Environment) (uri schema input : String) (r : Outcome) : Prop :=
  ∃ d v, Describes rules schema d ∧ InstanceOf input v ∧ Evaluates env uri d v r

def Validates (rules : Syntax) (env : Environment) (uri schema input : String) : Prop :=
  ∃ covered, Judgment rules env uri schema input (.valid covered)

theorem Judgment.unique (a : Judgment rules env uri schema input r)
    (b : Judgment rules env uri schema input t) : r = t := by
  obtain ⟨_, _, ad, av, x⟩ := a
  obtain ⟨_, _, bd, bv, y⟩ := b
  obtain rfl := ad.unique bd
  obtain rfl := av.unique bv
  exact x.unique y

theorem Judgment.invalid (h : Judgment rules env uri schema input .invalid) :
    ¬Validates rules env uri schema input := by
  rintro ⟨_, p⟩
  cases h.unique p

/-- Run the two-text judgment with an explicit depth bound. Absence of a
verdict includes interpretation and resolution failures. Use read and run
separately to inspect their causes. -/
def checkText (parse : String → Option JsonText.Value) (rules : Syntax)
    (env : Environment) (uri schema input : String) (n : Nat) : Option Outcome := do
  let raw ← (parse schema).bind fromTree
  let d ← (read rules raw).toOption
  let v ← (parse input).bind fromTree
  (run env uri d v n).toOption

private theorem toOption_some {x : Except ε α} : x.toOption = some a ↔ x = .ok a := by
  cases x <;> simp [Except.toOption]

/-- Soundness and completeness for the bounded family, independently of
the choice of exact parser. No one bound is assumed to work for all inputs. -/
theorem judgment_iff {parse} (p : JsonText.ExactParser parse) :
    Judgment rules env uri schema input r ↔
      ∃ n, checkText parse rules env uri schema input n = some r := by
  constructor
  · rintro ⟨d, v, ⟨raw, hs, hd⟩, hv, ev⟩
    obtain ⟨n, hr⟩ := evaluates_iff.mp ev
    refine ⟨n, ?_⟩
    simp [checkText, (instanceOf_iff p).mp hs, (instanceOf_iff p).mp hv, hd, hr,
      Except.toOption]
  · rintro ⟨n, h⟩
    obtain ⟨raw, hs, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, hr⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨d, v, ⟨raw, (instanceOf_iff p).mpr hs, toOption_some.mp hd⟩,
      (instanceOf_iff p).mpr hv,
      evaluates_iff.mpr ⟨n, toOption_some.mp hr⟩⟩

/-- The precise obligation for a normalization pass to the smaller language.
It must give a verdict on *every* instance and preserve it in both directions. -/
def Normalizes (env : Environment) (uri : String) (d : Document) (s : Schema) : Prop :=
  ∀ v, ∃ r, Evaluates env uri d v r ∧ (r.success ↔ s.Satisfies v)

theorem Normalizes.accepts (schemaOk : Describes rules schema d)
    (norm : Normalizes env uri d s) :
    Validates rules env uri schema input ↔ s.AcceptsText input := by
  constructor
  · rintro ⟨_, _, v, hd, hv, ev⟩
    obtain rfl := schemaOk.unique hd
    obtain ⟨_, p, same⟩ := norm v
    obtain rfl := ev.unique p
    exact ⟨v, hv, same.mp rfl⟩
  · rintro ⟨v, hv, h⟩
    obtain ⟨r, p, same⟩ := norm v
    cases r with
    | invalid => have := same.mpr h; contradiction
    | valid covered => exact ⟨covered, d, v, schemaOk, hv, p⟩

/-- Lift a normalization proof through any exact parser and conforming validator. -/
theorem Normalizes.correct {parse test} (schemaOk : Describes rules schema d)
    (norm : Normalizes env uri d s) (p : JsonText.ExactParser parse) (q : Conforms test) :
    Validates rules env uri schema input ↔
      ((parse input).bind fromTree).map (test s) = some true :=
  (norm.accepts schemaOk).trans (acceptsText_iff p q)

end JsonSchema.Draft202012
