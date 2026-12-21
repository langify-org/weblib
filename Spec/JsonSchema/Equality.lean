import JsonSchema.Value
import Init.Data.List.Sort.Lemmas

namespace JsonSchema.Value

def byKey (a b : String × Value) := decide (a.1 ≤ b.1)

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

private theorem key_trans (a b c : String × Value) :
    byKey a b → byKey b c → byKey a c := by
  simp only [byKey, decide_eq_true_eq]
  exact Std.le_trans

private theorem key_total (a b : String × Value) :
    byKey a b || byKey b a := by
  simp only [byKey, Bool.or_eq_true, decide_eq_true_eq]
  exact Std.le_total

private theorem sorted (fs : List (String × Value)) :
    (fs.mergeSort byKey).Pairwise (fun a b => byKey a b = true) :=
  List.pairwise_mergeSort key_trans key_total _

/-- Canonicalization is a projection. -/
@[simp] theorem canonical_idem (v : Value) : v.canonical.canonical = v.canonical := by
  cases v <;> simp only [canonical]
  case arr xs =>
    rw [List.map_map, arr.injEq]
    exact List.map_congr_left fun x _ => canonical_idem x
  case obj fs =>
    let f := fun p : String × Value => (p.1, canonical p.2)
    have sorted_map : ((fs.map f).mergeSort byKey).map f =
        ((fs.map f).map f).mergeSort byKey :=
      List.map_mergeSort (fun _ _ _ _ => rfl)
    have twice : (fs.map f).map f = fs.map f := by
      rw [List.map_map]
      apply List.map_congr_left
      intro p h
      exact congrArg (Prod.mk p.1) (canonical_idem p.2)
    rw [sorted_map, twice, List.mergeSort_of_pairwise (sorted _)]
termination_by sizeOf v
decreasing_by
  all_goals first | decreasing_tactic | (have := List.sizeOf_lt_of_mem h; cases p; simp at *; omega)

-- Stability of mergeSort preserves the first occurrence of any given key.
private theorem lookup_sorted (fs : List (String × Value)) (k : String) :
    (fs.mergeSort byKey).lookup k = fs.lookup k := by
  induction fs with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨name, v⟩ := p
    obtain ⟨before, after, whole, rest, earlier⟩ :=
      List.mergeSort_cons key_trans key_total (name, v) ps
    rw [whole, List.lookup_append]
    by_cases eq : k = name
    · subst k
      have absent : before.lookup name = none := by
        apply List.lookup_eq_none_iff.mpr
        intro b hb
        have lt := earlier b hb
        simp [byKey] at lt
        exact bne_iff_ne.mpr fun eq => lt (eq ▸ Std.le_refl _)
      simp [absent]
    · rw [rest, List.lookup_append] at ih
      simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr eq] using ih

theorem lookup_canonical (fs : List (String × Value)) (k : String) :
    ((fs.map fun p => (p.1, canonical p.2)).mergeSort byKey).lookup k =
      (fs.lookup k).map canonical := by
  rw [lookup_sorted]
  induction fs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨name, v⟩ := p
    by_cases eq : k = name
    · simp [eq]
    · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr eq, ih]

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
