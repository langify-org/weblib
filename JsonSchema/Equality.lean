import JsonSchema.Value
import Init.Data.List.Sort.Lemmas

namespace JsonSchema.Value

private def byKey (a b : String × Value) := decide (a.1 ≤ b.1)

/-- Core §4.2.2. Object order is immaterial, even inside arrays. The JSON
adapter already sorts fields, but Lean callers can also construct values. -/
def canonical : Value → Value
  | .arr xs => .arr (xs.map canonical)
  | .obj fs =>
    .obj ((fs.map fun p => (p.1, canonical p.2)).mergeSort byKey)
  | v => v
termination_by v => sizeOf v
decreasing_by
  · decreasing_tactic
  · have := List.sizeOf_lt_of_mem (by assumption : p ∈ fs)
    cases p; simp at *; omega

def Equivalent (a b : Value) : Prop := a.canonical = b.canonical

instance (a b : Value) : Decidable (Equivalent a b) :=
  inferInstanceAs (Decidable (a.canonical = b.canonical))

private theorem sorted (fs : List (String × Value)) :
    (fs.mergeSort byKey).Pairwise (fun a b => byKey a b = true) := by
  apply List.pairwise_mergeSort
  · simp only [byKey, decide_eq_true_eq]
    exact fun _ _ _ => Std.le_trans
  · simp only [byKey, Bool.or_eq_true, decide_eq_true_eq]
    exact fun _ _ => Std.le_total

private theorem same_member {fs : List (String × Value)} (keys : (fs.map Prod.fst).Nodup)
    (ha : a ∈ fs) (hb : b ∈ fs) (eq : a.1 = b.1) : a = b := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have ij : i = j := keys.getElem_inj (hi := by simpa using hi) (hj := by simpa using hj)
    |>.mp (by simpa using eq)
  subst j; rfl

/-- Reordering an object with unique keys preserves its value. -/
theorem equivalent_of_perm {xs ys : List (String × Value)}
    (keys : (xs.map Prod.fst).Nodup) (perm : xs.Perm ys) :
    Equivalent (.obj xs) (.obj ys) := by
  let normalize := fun p : String × Value => (p.1, canonical p.2)
  have unique : ((xs.map normalize).map Prod.fst).Nodup := by
    simpa [List.map_map, Function.comp_def, normalize] using keys
  have left := List.mergeSort_perm (xs.map normalize) byKey
  have right := (List.mergeSort_perm (ys.map normalize) byKey).trans (perm.map normalize).symm
  simp only [Equivalent, canonical, obj.injEq]
  apply List.Perm.eq_of_pairwise _ (sorted _) (sorted _) (left.trans right.symm)
  intro a b ha hb ab ba
  simp only [byKey, decide_eq_true_eq] at ab ba
  exact same_member unique (left.mem_iff.mp ha) (right.mem_iff.mp hb) (Std.le_antisymm ab ba)

end JsonSchema.Value
