import Http.Presentation

/-!
# Generating a Content-Type header
RFC 9110 §§5.3, 6.3, 6.5.1 and 8.3. Content-Type is a header field.
A single trailer occurrence would pass a multiplicity check in
isolation. Keep placement, common parameter constraints,
presence advice and the truth of a declaration separate.
-/

namespace Http.ContentType

/-- Structural checks for a sender, with the declared data if present.
Absence is allowed. A media registration can impose further constraints. -/
def Generated (fs : Fields) (declared : Option Media) : Prop :=
  Selects name fs.trailers [] ∧ match declared with
    | none => Selects name fs.headers []
    | some m => Indicates fs.headers m ∧ m.CommonParameters

theorem Generated.unique (a : Generated fs x) (b : Generated fs y) : x = y := by
  cases x <;> cases y
  · rfl
  · obtain ⟨_, sel, _⟩ := b.2.1
    cases sel.unique a.2
  · obtain ⟨_, sel, _⟩ := a.2.1
    cases sel.unique b.2
  · exact congrArg some (a.2.1.unique b.2.1)

/-- A recipient following the strict profile obtains exactly the
sender's media and decoded data, with no dependence on inspection. -/
theorem Generated.delivery_iff (h : Generated fs (some m)) :
    Presents decode inspect fs.headers (.enclosed coded) p ↔
      ∃ data, decode fs.headers coded data ∧ p = ⟨.declared m, some data⟩ := by
  constructor
  · intro present
    obtain ⟨_, eq, decoded⟩ := present.enclosed
    have chosen := present.1.no_override h.2.1
    exact ⟨_, decoded, by rw [← chosen, ← eq]⟩
  · rintro ⟨_, decoded, rfl⟩
    exact ⟨h.2, decoded⟩

/-- A sending profile prepends a freshly encoded header. It may not
silently overwrite or repair an existing declaration. -/
def Inserts (m : Media) (fs gs : Fields) : Prop :=
  Generated gs (some m) ∧ gs = {fs with headers := ⟨name, m.encode.spell⟩ :: fs.headers}

/-- Exact preconditions for insertion. In particular an existing but
malformed declaration or a trailer with this name precludes insertion. -/
theorem inserts_iff :
    Inserts m fs gs ↔ Generated fs none ∧ m.Encodable ∧ m.CommonParameters ∧
      gs = {fs with headers := ⟨name, m.encode.spell⟩ :: fs.headers} := by
  constructor
  · rintro ⟨gen, rfl⟩
    obtain ⟨_, sel, _, read⟩ := gen.2.1
    have seen := values_iff.mpr sel
    rw [values_cons, ite_eq_left (show SameName name name from rfl)] at seen
    exact ⟨⟨gen.1, values_iff.mp (List.cons.inj seen).2⟩, Media.encodable_iff.mpr ⟨_, read⟩,
      gen.2.2, rfl⟩
  · rintro ⟨no, ok, unique, rfl⟩
    exact ⟨⟨no.1, ⟨_, .keep rfl no.2, ok.fieldValue, ok.represents⟩, unique⟩, rfl⟩

/-- A new header preserves the message-wide multiplicity rule, including
for other names with occurrences in both sections. -/
theorem Inserts.repetition (h : Inserts m fs gs) (ok : fs.Repetition r profile) :
    gs.Repetition r profile := by
  obtain ⟨no, _, _, rfl⟩ := inserts_iff.mp h
  intro k
  rw [values_cons]
  split
  · rename_i same
    change SameName name k at same
    left
    simp [← same.values_eq, values_iff.mpr no.1, values_iff.mpr no.2]
  · exact ok k

theorem Inserts.unchanged (h : Inserts m fs gs) (other : ¬ SameName name k) :
    values k gs.headers = values k fs.headers ∧ gs.trailers = fs.trailers := by
  rw [h.2, values_cons]
  simp [other]

end Http.ContentType
