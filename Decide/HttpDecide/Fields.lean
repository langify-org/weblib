import Http.Combination
import HttpDecide.Lexical
import HttpDecide.Names

/-!
# Checking and extracting fields
RFC 9110 §§5.1–5.3. Keep a copy of the original section for spelling
and ordering. Detect prohibited repetitions across both sections.
-/

namespace Http

def Field.check (f : Field) : Bool := isToken f.name && isFieldValue f.value

theorem Field.check_iff {f : Field} : f.check ↔ f.Valid := by
  simp [check, Valid, isToken_iff, isFieldValue_iff]

/-- Fold the query once and collect matching values in a single pass. -/
def lookupAll (name : Octets) (fs : Section) : List Octets :=
  let k := foldCase name
  fs.filterMap fun f => if foldCase f.name == k then some f.value else none

theorem lookupAll_eq (name : Octets) (fs : Section) : lookupAll name fs = values name fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [lookupAll, beq_iff_eq] at *
    by_cases h : foldCase f.name = foldCase name <;> simp [h, ih, values_cons, SameName]

theorem lookupAll_iff : lookupAll name fs = vs ↔ Selects name fs vs := by
  rw [lookupAll_eq, values_iff]

/-- Comma-SP concatenation alone. Use `mergeList` for permission to
replace the original lines under a list declaration. -/
def commaSP (vs : List Octets) : Option Octets :=
  if vs.isEmpty then none else some (List.intercalate [44, 32] vs)

theorem commaSP_iff : commaSP vs = some out ↔ CommaSP vs out := by
  simp [commaSP, CommaSP, eq_comm (a := out)]

namespace Fields

private theorem unique_iff (fs : Section) :
    (fs.map (foldCase ∘ Field.name)).Nodup ↔ ∀ n, (values n fs).length ≤ 1 := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    rw [List.map_cons, List.nodup_cons, ih]
    have absent : foldCase f.name ∉ fs.map (foldCase ∘ Field.name) ↔ values f.name fs = [] := by
      simp [values_eq_nil, SameName]
    rw [Function.comp_apply, absent]
    constructor
    · rintro ⟨empty, ok⟩ n
      rw [values_cons]
      split
      · rename_i e
        rw [← e.values_eq, empty]
        exact Nat.le_refl _
      · exact ok n
    · intro ok
      refine ⟨?_, fun n => ?_⟩
      · simpa [values_cons, SameName] using ok f.name
      · specialize ok n
        rw [values_cons] at ok
        split at ok <;> simp_all

private def allowCookies (profile : Multiplicity) (fs : Fields) : Bool :=
  profile == .cookieResponse && (lookupAll (bytes "set-cookie") fs.trailers).isEmpty

private def permit (r : ListRegistry) (cookies : Bool) (key : Octets) : Bool :=
  !(r.lookup key).isEmpty || (key == bytes "set-cookie" && cookies)

private theorem permit_iff :
    permit r (allowCookies profile fs) (foldCase n) ↔ Repeatable r profile fs n := by
  have eq : foldCase (bytes "set-cookie") = bytes "set-cookie" := by decide +kernel
  simp only [permit, allowCookies, Repeatable, lookupAll_eq, ← values_iff, Bool.not_eq_true', Bool.eq_false_iff,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, SameName,
    ListRegistry.lookup, foldCase_idempotent, eq]
  by_cases h : foldCase n = bytes "set-cookie"
  · have same : SameName n (bytes "set-cookie") := h
    rw [same.values_eq]
    simp [h]
  · simp [h]

/-- Check §5.3 multiplicity without grouping the input into a dictionary. -/
def repetition (r : ListRegistry) (profile : Multiplicity) (fs : Fields) : Bool :=
  let cookies := allowCookies profile fs
  let lines := (fs.headers ++ fs.trailers).filter fun f => !permit r cookies (foldCase f.name)
  distinctNames (lines.map (foldCase ∘ Field.name))

theorem repetition_iff : repetition r profile fs ↔ Repetition r profile fs := by
  rw [repetition, distinctNames_iff, unique_iff, Repetition]
  apply forall_congr'
  intro n
  rw [values_filter (keep := fun k => !permit r (allowCookies profile fs) k), values_append, ← permit_iff]
  cases permit r (allowCookies profile fs) (foldCase n) <;> simp

end Fields
end Http
