import Http.Value

/-!
# Field sections
RFC 9110 (June 2022), §§5–5.3. A section is an ordered family of
occurrences after version-specific extraction. Keep invalid data in
the domain so that rejection and recovery have something to describe.
-/

namespace Http

/-- One line after extraction. A sender or a strict recipient can
require `Field.Valid`. No colon or version-specific framing is implied. -/
structure Field where
  name : Octets
  value : Octets
  deriving Repr, DecidableEq

def Field.Valid (f : Field) : Prop := Token f.name ∧ FieldValue f.value

abbrev Section := List Field

/-- Even when names coincide, the two sections are not one lookup
domain. The sender's restriction on repetition spans both. -/
structure Fields where
  headers : Section := []
  trailers : Section := []
  deriving Repr, DecidableEq

/-- §5.2. Witnesses identify the occurrences in order. An absent name
selects `[]`, a single empty line selects `[[]]`. -/
inductive Selects (name : Octets) : Section → List Octets → Prop where
  | nil : Selects name [] []
  | keep : SameName f.name name → Selects name fs xs → Selects name (f :: fs) (f.value :: xs)
  | skip : ¬SameName f.name name → Selects name fs xs → Selects name (f :: fs) xs

theorem Selects.append (h : Selects n fs xs) (k : Selects n gs ys) :
    Selects n (fs ++ gs) (xs ++ ys) := by
  induction h with
  | nil => exact k
  | keep eq _ ih => exact .keep eq ih
  | skip ne _ ih => exact .skip ne ih

theorem Selects.unique (h : Selects n fs xs) (k : Selects n fs ys) : xs = ys := by
  induction h generalizing ys with
  | nil => cases k; rfl
  | keep eq _ ih | skip ne _ ih =>
    cases k <;> first | contradiction | (congr 1; apply ih; assumption) | exact ih (by assumption)

/-- The projection fixed by §5.2, prior to any choice of combination. -/
def values (name : Octets) (fs : Section) : List Octets :=
  let key := foldCase name
  (fs.filter fun f => foldCase f.name == key).map Field.value

@[simp] theorem values_nil (n : Octets) : values n [] = [] := rfl

theorem values_cons (n : Octets) (f : Field) (fs : Section) :
    values n (f :: fs) = if SameName f.name n then f.value :: values n fs else values n fs := by
  by_cases e : foldCase f.name = foldCase n <;> simp [values, SameName, e]

theorem values_select (n : Octets) (fs : Section) : Selects n fs (values n fs) := by
  induction fs with
  | nil => exact .nil
  | cons f fs ih =>
    rw [values_cons]
    split
    · exact .keep (by assumption) ih
    · exact .skip (by assumption) ih

theorem values_iff : values n fs = xs ↔ Selects n fs xs :=
  ⟨fun eq => eq ▸ values_select n fs, (values_select n fs).unique⟩

@[simp] theorem values_append (n : Octets) (fs gs : Section) :
    values n (fs ++ gs) = values n fs ++ values n gs :=
  values_iff.mpr ((values_select n fs).append (values_select n gs))

theorem selects_append_iff :
    Selects n (fs ++ gs) xs ↔ ∃ ys zs, Selects n fs ys ∧ Selects n gs zs ∧ xs = ys ++ zs := by
  simp [← values_iff, eq_comm (a := xs)]

theorem SameName.values_eq (h : SameName n k) (fs : Section) : values n fs = values k fs := by
  simp only [values, show foldCase n = foldCase k from h]

theorem values_eq_nil : values n fs = [] ↔ ∀ f ∈ fs, ¬SameName f.name n := by
  simp [values, List.filter_eq_nil_iff, SameName]

theorem mem_values : v ∈ values n fs ↔ ∃ f ∈ fs, SameName f.name n ∧ f.value = v := by
  simp [values, SameName, and_assoc]

/-- Filtering by a case-insensitive name set either removes the entire
projection or preserves it verbatim. It cannot change its order. -/
theorem values_filter (keep : Octets → Bool) (n : Octets) (fs : Section) :
    values n (fs.filter fun f => keep (foldCase f.name)) =
      if keep (foldCase n) then values n fs else [] := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    by_cases h : SameName f.name n
    · have eq : foldCase f.name = foldCase n := h
      cases e : keep (foldCase n) <;> simp [values_cons, eq, e, h, ih]
    · cases e : keep (foldCase f.name) <;> simp [e, values_cons, h, ih]

/-- §5.3. Equality of all per-name sequences before optional combination. -/
def SameFields (s t : Section) : Prop := ∀ n, values n s = values n t

theorem SameFields.symm (h : SameFields s t) : SameFields t s := fun n => (h n).symm

theorem SameFields.trans (h : SameFields s t) (k : SameFields t u) : SameFields s u :=
  fun n => (h n).trans (k n)

theorem SameFields.append (h : SameFields s t) (k : SameFields u v) : SameFields (s ++ u) (t ++ v) :=
  fun n => by rw [values_append, values_append, h n, k n]

/-- Shared abstraction for a spelling-preserving transport and one
reporting names in lowercase. Neither version's framing is specified. -/
theorem lower_names (fs : Section) :
    SameFields (fs.map fun f => {f with name := foldCase f.name}) fs := by
  intro n
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    by_cases e : foldCase f.name = foldCase n <;> simp [values_cons, SameName, ih, e]

end Http
