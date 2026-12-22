import Http.Fields
import Std.Data.TreeMap

/-!
# A reusable index for repeated queries on the same section
RFC 9110 §§5.1–5.2. This is an additional view. The section itself
retains spelling and the interleaving of unrelated field names.
-/

namespace Http

abbrev Index := Std.TreeMap Octets (List Octets)

def index (s : Section) : Index :=
  s.foldr (fun f m => m.alter (foldCase f.name) (fun vs => some (f.value :: vs.getD []))) ∅

private theorem index_eq (s : Section) (k : Octets) :
    (index s)[k]? =
      if foldCase k = k ∧ values k s ≠ [] then some (values k s) else none := by
  induction s with
  | nil => simp [index]
  | cons f s ih =>
    simp only [index, List.foldr_cons, Std.TreeMap.getElem?_alter, Std.compare_eq_iff_eq] at *
    by_cases h : foldCase f.name = k
    · subst k
      rw [ih]
      cases h : values (foldCase f.name) s <;> simp [values_cons, SameName, h]
    · by_cases e : foldCase k = k
      · simp [h, ih, values_cons, SameName, e]
      · simp [h, ih, e]

theorem index_iff :
    (index s)[k]? = some vs ↔ foldCase k = k ∧ vs ≠ [] ∧ Selects k s vs := by
  rw [index_eq, ← values_iff]
  split <;> grind

def Index.lookup (m : Index) (name : Octets) : List Octets := m.getD (foldCase name) []

theorem Index.lookup_iff : (index s).lookup n = vs ↔ Selects n s vs := by
  have eq : SameName (foldCase n) n := foldCase_idempotent _
  rw [lookup, Std.TreeMap.getD_eq_getD_getElem?, index_eq, eq.values_eq, ← values_iff]
  cases values n s <;> simp

end Http
