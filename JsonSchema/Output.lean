import JsonSchema.Document

namespace JsonSchema.Draft202012

/-- Core §12.4.1. The minimal flag output carries a single Boolean field. -/
def flag (b : Bool) : Value := .obj [("valid", .boolean b)]

/-- Relate three JSON texts without prescribing whitespace or escaping. -/
def Flag (rules : Syntax) (env : Environment) (uri schema input output : String) : Prop :=
  ∃ r, Judgment rules env uri schema input r ∧ InstanceOf output (flag r.success)

theorem flag_representable (b : Bool) : ∃ text, InstanceOf text (flag b) := by
  rw [InstanceOf, JsonText.Model.representable_iff]
  exact ⟨.obj [(JsonText.Units.encode "valid", .boolean b)], by
    simp [flag, model, JsonText.Model.interpret, List.mapM_cons]⟩

theorem Flag.iff_judgment :
    (∃ output, Flag rules env uri schema input output ∧ InstanceOf output (flag b)) ↔
      ∃ r, Judgment rules env uri schema input r ∧ r.success = b := by
  constructor
  · rintro ⟨_, ⟨r, p, h⟩, q⟩
    exact ⟨r, p, by simpa [flag] using h.unique q⟩
  · rintro ⟨r, p, rfl⟩
    obtain ⟨s, h⟩ := flag_representable r.success
    exact ⟨s, ⟨r, p, h⟩, h⟩

theorem Flag.positive :
    (∃ output, Flag rules env uri schema input output ∧ InstanceOf output (flag true)) ↔
      Validates rules env uri schema input := by
  rw [iff_judgment]
  constructor
  · rintro ⟨_ | covered, p, h⟩
    · contradiction
    · exact ⟨covered, p⟩
  · rintro ⟨covered, p⟩
    exact ⟨.valid covered, p, rfl⟩

/-- In particular, a failure to resolve a reference cannot justify a negative flag. -/
theorem Flag.negative :
    (∃ output, Flag rules env uri schema input output ∧ InstanceOf output (flag false)) ↔
      Judgment rules env uri schema input .invalid := by
  rw [iff_judgment]
  constructor
  · rintro ⟨_ | _, p, h⟩
    · exact p
    · contradiction
  · exact fun p => ⟨.invalid, p, rfl⟩

end JsonSchema.Draft202012
