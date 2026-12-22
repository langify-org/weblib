import Http.Lexical

/-!
# Field values
RFC 9110 §5.5. A complete field value has especially simple endpoints
even though the grammar admits many derivations. This file proves the
characterization, including the unusual two-octet case.
-/

namespace Http
open Matches

/-- After exclusion of surrounding whitespace. Empty is valid. -/
def FieldValue (s : Octets) : Prop :=
  (∀ b ∈ s, fieldOctet b) ∧ (∀ b, s.head? = some b → fieldVChar b) ∧
    (∀ b, s.getLast? = some b → fieldVChar b)

/-- §5.5 SHOULD for a new field definition. Existing fields can contain
obs-text. An encoding carried in visible ASCII uses its own rules. -/
def AsciiField (language : Octets → Prop) : Prop :=
  ∀ s, language s → FieldValue s ∧ ∀ b ∈ s, b < 128

def dangerous (b : UInt8) : Bool := b == 0 || b == 10 || b == 13

theorem FieldValue.no_danger (h : FieldValue s) (m : b ∈ s) : dangerous b = false := by
  have safe : ∀ c, fieldOctet c → dangerous c = false := by decide +kernel
  exact safe b (h.1 _ m)

theorem FieldValue.append (hx : FieldValue x) (hy : FieldValue y) : FieldValue (x ++ y) := by
  refine ⟨List.forall_mem_append.mpr ⟨hx.1, hy.1⟩, ?_, ?_⟩
  · intro b hb
    rw [List.head?_append, Option.or_eq_some_iff] at hb
    exact hb.elim (hx.2.1 _) fun h => hy.2.1 _ h.2
  · intro b hb
    rw [List.getLast?_append, Option.or_eq_some_iff] at hb
    exact hb.elim (hy.2.2 _) fun h => hx.2.2 _ h.2

/-- Only insert whitespace between two nonempty values. This statement
is about the field envelope. A field-specific grammar must also allow
whitespace at the chosen position. -/
theorem FieldValue.between (hx : FieldValue x) (nx : x ≠ []) (pad : OWS p)
    (hy : FieldValue y) (ny : y ≠ []) : FieldValue (x ++ p ++ y) := by
  have ws : ∀ b ∈ p, fieldOctet b := fun b m => by simp [fieldOctet, pad b m]
  refine ⟨List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨hx.1, ws⟩, hy.1⟩, ?_, ?_⟩
  · intro b hb
    rw [List.head?_append, List.head?_append] at hb
    exact hx.2.1 b (by cases x <;> simp_all)
  · intro b hb
    rw [List.getLast?_append, Option.or_eq_some_iff] at hb
    exact hy.2.2 b (hb.resolve_right fun h => ny (List.getLast?_eq_none_iff.mp h.1))

theorem Token.fieldValue (h : Token s) : FieldValue s := by
  have vis : ∀ b, tchar b → fieldVChar b := by decide +kernel
  exact ⟨h.fieldOctets, fun b hb => vis _ (h.2 b (List.mem_of_mem_head? hb)),
    fun b hb => vis _ (h.2 b (List.mem_of_mem_getLast? hb))⟩

private theorem content_iff : Matches (.ref "field-content") s ↔
    ∃ a t, s = a :: t ∧ fieldVChar a ∧
      (t = [] ∨ ∃ mid b, t = mid ++ [b] ∧ mid ≠ [] ∧ (∀ x ∈ mid, fieldOctet x) ∧ fieldVChar b) := by
  rw [rule "field-content" (.seq (.ref "field-vchar")
        (.rep 0 (some 1) (.seq (.rep 1 none (.ref "field-octet")) (.ref "field-vchar"))))]
  simp only [seq_iff, opt_iff, fieldVChar_symbol _, fieldOctet_symbol.many,
    Nat.one_le_iff_ne_zero, ne_eq, List.length_eq_zero_iff]
  constructor
  · rintro ⟨_, t, ⟨a, rfl, ha⟩, tail, rfl⟩
    refine ⟨a, t, rfl, ha, tail.imp_right ?_⟩
    rintro ⟨m, _, ⟨ne, ok⟩, ⟨b, rfl, hb⟩, rfl⟩
    exact ⟨m, b, rfl, ne, ok, hb⟩
  · rintro ⟨a, t, rfl, ha, tail⟩
    refine ⟨[a], t, ⟨_, rfl, ha⟩, tail.imp_right ?_, rfl⟩
    rintro ⟨m, b, rfl, ne, ok, hb⟩
    exact ⟨m, [b], ⟨ne, ok⟩, ⟨_, rfl, hb⟩, rfl⟩

private theorem of_content (h : Matches (.ref "field-content") s) : FieldValue s := by
  obtain ⟨a, t, rfl, ha, rfl | ⟨m, b, rfl, _, ok, hb⟩⟩ := content_iff.mp h
  · simp [FieldValue, fieldOctet, ha]
  · refine ⟨List.forall_mem_cons.mpr ⟨by simp [fieldOctet, ha],
      List.forall_mem_append.mpr ⟨ok, by simp [fieldOctet, hb]⟩⟩, by simpa, ?_⟩
    change ∀ x, ((a :: m) ++ [b]).getLast? = some x → fieldVChar x
    rw [List.getLast?_concat]
    simpa

/-- No need to search partitions. Two adjacent visible octets require
two productions. Any longer nonempty value fits in one. -/
theorem fieldValue_iff : Syntax "field-value" s ↔ FieldValue s := by
  change Matches (.ref "field-value") s ↔ _
  rw [rule "field-value" (.rep 0 none (.ref "field-content")), star_iff]
  constructor
  · rintro ⟨parts, each, rfl⟩
    induction parts with
    | nil => simp [FieldValue]
    | cons x xs ih =>
      obtain ⟨one, rest⟩ := List.forall_mem_cons.mp each
      exact (of_content one).append (ih rest)
  · intro h
    have single (a : UInt8) (v : fieldVChar a) : Matches (.ref "field-content") [a] :=
      content_iff.mpr ⟨a, [], rfl, v, .inl rfl⟩
    cases s with
    | nil => exact ⟨[], by simp⟩
    | cons a t =>
      have ha := h.2.1 a rfl
      by_cases empty : t = []
      · subst t
        exact ⟨[[a]], by simp [single a ha]⟩
      obtain ⟨m, eq⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast empty)
      generalize t.getLast empty = b at eq
      subst t
      have hb := h.2.2 b (List.getLast?_concat (l := a :: m))
      by_cases two : m = []
      · subst m
        exact ⟨[[a], [b]], by simp [single a ha, single b hb]⟩
      · have ok : ∀ x ∈ m, fieldOctet x :=
          (List.forall_mem_append.mp (List.forall_mem_cons.mp h.1).2).1
        have one := content_iff.mpr
          ⟨a, m ++ [b], rfl, ha, .inr ⟨m, b, rfl, two, ok, hb⟩⟩
        exact ⟨[a :: (m ++ [b])], by simp [one]⟩

end Http
