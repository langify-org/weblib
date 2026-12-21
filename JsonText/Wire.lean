import JsonText.Uniqueness
import Utf8

namespace JsonText

/-- §8.1. Network interchange uses UTF-8. The text starts at byte zero. -/
def Wire (bytes : ByteArray) (v : Value) : Prop :=
  ∃ s : String, s.toUTF8 = bytes ∧ Text s v

/-- The interchange rule implies the independent RFC 3629 byte grammar. -/
theorem Wire.valid (h : Wire bytes v) : Utf8.Valid bytes := by
  obtain ⟨s, eq, _⟩ := h
  exact (Utf8.valid_iff_encodes _).mpr ⟨s, eq⟩

theorem wire_iff : Wire bytes v ↔ ∃ s, String.fromUTF8? bytes = some s ∧ Text s v := by
  simp only [Wire, Utf8.decode_iff]

theorem wire_utf8 : Wire s.toUTF8 v ↔ Text s v := by
  simp [Wire, String.toByteArray_inj]

theorem Wire.unique (a : Wire bytes v) (b : Wire bytes w) : v = w := by
  obtain ⟨_, rfl, h⟩ := a
  exact h.unique (wire_utf8.mp b)

/-- U+FEFF may occur inside a string, but it cannot start a text. -/
theorem no_bom (s : String) : ¬Grammatical ("\uFEFF" ++ s) := by
  rintro ⟨v, ts, h, _⟩
  rw [String.toList_append] at h
  cases ts <;> contradiction

/-- An optional receiver concession, kept out of the sender's grammar. -/
def WithBOM (bytes : ByteArray) (v : Value) : Prop :=
  ∃ s : String, ("\uFEFF" ++ s).toUTF8 = bytes ∧ Text s v

theorem WithBOM.disjoint (h : WithBOM bytes v) : ¬Wire bytes w := by
  obtain ⟨s, rfl, _⟩ := h
  exact fun p => no_bom s ⟨w, wire_utf8.mp p⟩

/-- Ignoring a leading BOM adds inputs without changing any existing meaning. -/
theorem WithBOM.unique (a : WithBOM bytes v) (b : WithBOM bytes w) : v = w := by
  obtain ⟨s, rfl, h⟩ := a
  obtain ⟨t, eq, k⟩ := b
  have same : t = s := by simpa [String.toByteArray_inj] using eq
  exact h.unique (same ▸ k)

end JsonText
