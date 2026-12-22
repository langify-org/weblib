import Http.Equivalence

/-!
# Charset labels
RFC 9110 §8.3.2, verified erratum 7419. Comparing a parameter with a
plain token is distinct from resolving an IANA alias, decoding text,
or validating a registration. In particular, HTTP parameter syntax
also admits quoted octets that are not names in the registry.
-/

namespace Http.Charset

/-- The spelling restriction for primary names of charsets registered
for text, RFC 2978 §2.3 with verified errata 1912 and 5433. -/
def primaryOctet (b : UInt8) : Bool :=
  (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) ||
    [33, 35, 36, 37, 38, 43, 45, 94, 95, 96, 126].contains b

def PrimarySyntax (s : Octets) : Prop := s ≠ [] ∧ ∀ b ∈ s, primaryOctet b

/-- With the second correction there is no longer a brace exception.
The converse fails, for example for a token containing a period. -/
theorem PrimarySyntax.token (h : PrimarySyntax s) : Token s :=
  ⟨h.1, fun b hb => (show ∀ c, primaryOctet c → tchar c by decide +kernel) b (h.2 b hb)⟩

/-- A single declaration has this ASCII-folded value. No first/last-wins
rule, default charset or membership in a registry is implied. -/
def Label (m : Media) (label : Octets) : Prop :=
  ∃ v, m.valuesFor (bytes "charset") = [v] ∧ foldCase v = label

theorem Label.unique (h : Label m x) (g : Label m y) : x = y := by
  obtain ⟨v, hv, rfl⟩ := h
  obtain ⟨w, hw, rfl⟩ := g
  rw [(List.cons.inj (hv.symm.trans hw)).1]

/-- When a registry profile explicitly ignores the parameter, two
equivalent types need not agree on the charset label. -/
theorem Label.transfer (h : Label m x) (eq : Media.Equivalent r m n)
    (relevant : r m.toEssence.fold (bytes "charset") ≠ .ignored) : Label n x := by
  have p := eq.values (bytes "charset")
  rw [Media.normalized_values, Media.normalized_values, ← eq.1] at p
  simp [ParameterRules.comparison, relevant,
    show foldCase (bytes "charset") = bytes "charset" by decide +kernel,
    show bytes "charset" ≠ bytes "boundary" by decide +kernel] at p
  rw [List.map_eq_singleton_iff.mpr h] at p
  exact List.map_eq_singleton_iff.mp (by simpa using p.symm)

end Http.Charset
