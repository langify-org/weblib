import Http.Equivalence

/-!
# Multipart boundary parameters
RFC 9110 §8.3.3, RFC 2045 §5.1 and RFC 2046 §5.1.1. Use the decoded
parameter, including a quoted colon or internal space. Never fold the
boundary itself or choose a winner among duplicate declarations.
-/

namespace Http.Multipart

def bchar (b : UInt8) : Bool :=
  (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) ||
    [39, 40, 41, 43, 95, 44, 45, 46, 47, 58, 61, 63].contains b

/-- Space is allowed internally and initially, but never at the end. -/
def Boundary (s : Octets) : Prop :=
  1 ≤ s.length ∧ s.length ≤ 70 ∧ (∀ b ∈ s, bchar b ∨ b = 32) ∧ s.getLast? ≠ some 32

def Declares (m : Media) (b : Octets) : Prop :=
  foldCase m.type = bytes "multipart" ∧ m.valuesFor (bytes "boundary") = [b] ∧ Boundary b

theorem Declares.unique (a : Declares m x) (b : Declares m y) : x = y :=
  (List.cons.inj (a.2.1.symm.trans b.2.1)).1

/-- Even when the registry ignores unrelated parameters, semantic
equivalence preserves the exact delimiter, with multiplicity one. -/
theorem Declares.transfer (h : Declares m b) (eq : Media.Equivalent r m n) : Declares n b := by
  have k : foldCase n.type = bytes "multipart" :=
    (congrArg Essence.type eq.1).symm.trans h.1
  have perm := eq.values (bytes "boundary")
  rw [Media.normalized_values, Media.normalized_values, ← eq.1] at perm
  simp only [ParameterRules.comparison, Essence.fold, h.1, h.2.1,
    show foldCase (bytes "boundary") = bytes "boundary" by decide +kernel, and_self, ite_true] at perm
  refine ⟨k, ?_, h.2.2⟩
  simpa using perm.symm

def dash (b : Octets) := 45 :: 45 :: b

end Http.Multipart

namespace Http.Media

/-- The parameter checks shared by the strict Content-Type operations.
Check these *after* the syntax (§8.3.1, RFC 6838 §4.3). A multipart
declaration must have a usable delimiter (§8.3.3). Additional conditions
for individual types still belong to their definitions. -/
def CommonParameters (m : Media) : Prop :=
  m.UniqueNames ∧ (foldCase m.type = bytes "multipart" → ∃ b, Multipart.Declares m b)

theorem CommonParameters.normalize (h : CommonParameters m) (r : ParameterRules) :
    (m.normalize r).CommonParameters := by
  refine ⟨h.1.normalize r, fun multipart => ?_⟩
  change foldCase (foldCase m.type) = _ at multipart
  obtain ⟨_, dec⟩ := h.2 (by simpa using multipart)
  exact ⟨_, dec.transfer (equivalent_normalize r m).symm⟩

end Http.Media
