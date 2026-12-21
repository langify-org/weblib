import JsonTextLean.Correctness

/-! A witness for the exact parser contract. For small inputs and proofs.
No resource limits, Unicode repair, object normalization or BOM tolerance. -/
namespace JsonText

def parse (s : String) : Option Value := do
  let ts ← tokens s.toList
  let (v, rest) ← Parser.value ts.length ts
  if rest.isEmpty then some v else none

theorem parse_exact : ExactParser parse := by
  intro s v
  constructor
  · intro h
    obtain ⟨ts, p, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨w, rest⟩, q, h⟩ := Option.bind_eq_some_iff.mp h
    cases rest with
    | nil => cases h; exact ⟨ts, tokens_iff.mp p, Parser.value_iff.mp q⟩
    | cons => contradiction
  · rintro ⟨ts, p, q⟩
    simp [parse, tokens_iff.mpr p, Parser.value_iff.mpr q]

instance (s : String) : Decidable (Grammatical s) :=
  decidable_of_iff (parse s).isSome (by
    simp only [Grammatical, Option.isSome_iff_exists, parse_exact s])

/-- Strict UTF-8 interchange. Do not strip a leading BOM. -/
def parseBytes (bytes : ByteArray) : Option Value :=
  (String.fromUTF8? bytes).bind parse

theorem parseBytes_iff : parseBytes bytes = some v ↔ Wire bytes v := by
  constructor
  · intro h
    obtain ⟨s, p, q⟩ := Option.bind_eq_some_iff.mp h
    refine ⟨s, ?_, (parse_exact s v).mp q⟩
    unfold String.fromUTF8? at p
    split at p
    · cases p; rfl
    · contradiction
  · rintro ⟨s, rfl, h⟩
    exact Option.bind_eq_some_iff.mpr ⟨s, by
      rw [String.toUTF8_eq_toByteArray, String.fromUTF8?, dite_eq_left s.isValidUTF8]
      rfl, (parse_exact s v).mpr h⟩

end JsonText
