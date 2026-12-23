import Http.Coalesce
import HttpDecide.Fields
import HttpDecide.ListScanner

/-!
# Certified list merges
RFC 9110 §§5.2–5.3. A grammar for each original line and a bound on
the total number of members justify this sending profile.
-/

namespace Http

namespace ListRule.Scanner

private def collect {p : Octets → α → Prop} (sc : Scanner p) (vs : List Octets) : Option (List α) :=
  (vs.mapM (sc.sender { minimum := 1 })).map List.flatten

private theorem one {sc : Scanner p} :
    sc.sender { minimum := 1 } s = some xs ↔ Separated (Member p) s xs := by
  rw [Scanner.sender_iff]
  constructor
  · rintro ⟨size, ⟨_, rfl⟩ | h⟩
    · simp [Bounds.Allows] at size
    · exact h
  · intro h
    exact ⟨by simp [Bounds.Allows, Nat.one_le_iff_ne_zero, h.nonempty], .inr h⟩

private theorem collect_iff {sc : Scanner p} : sc.collect vs = some xs ↔ Lines p vs xs := by
  induction vs generalizing xs with
  | nil =>
    constructor
    · intro h; cases h; exact .nil
    · intro h; cases h; rfl
  | cons v vs ih =>
    simp [collect, List.mapM_cons, Option.bind_eq_some_iff, Option.map_eq_some_iff, one] at ih ⊢
    constructor
    · rintro ⟨a, first, as, rest, rfl⟩
      exact .cons first (ih.mp ⟨as, rest, rfl⟩)
    · intro h
      cases h with
      | cons first rest =>
        obtain ⟨as, ok, rfl⟩ := ih.mpr rest
        exact ⟨_, first, as, ok, rfl⟩

end ListRule.Scanner

/-- A caller supplies a scanner for the *declared* list alternative.
There is no such argument for Content-Type or Set-Cookie. The caller
still chooses its own length limits. -/
def mergeList (r : ListRegistry) (name : Octets) {d : ListAlternative}
    (_declared : d ∈ r.lookup name) (sc : ListRule.Scanner d.member)
    (s : Section) : Option (Octets × List d.Value) := do
  let vs := lookupAll name s
  guard (isToken name && vs.all isFieldValue)
  let xs ← sc.collect vs
  if !d.bounds.check xs.length then none else
    return (← commaSP vs, xs)

theorem mergeList_iff {r : ListRegistry} {d : ListAlternative} {xs : List d.Value}
    (declared : d ∈ r.lookup name) (sc : ListRule.Scanner d.member) :
    mergeList r name declared sc s = some (out, xs) ↔ PreferredMerge r name d s out xs := by
  simp [mergeList, guard, lookupAll_eq, Option.bind_eq_some_iff, ListRule.Scanner.collect_iff,
    Bounds.check_iff, commaSP_iff, isToken_iff, isFieldValue_iff]
  constructor
  · rintro ⟨⟨token, valid⟩, _, lines, count, _, pad, rfl, rfl⟩
    exact ⟨token, valid, ⟨declared, _, values_select _ _, pad.joined, lines, count⟩, pad⟩
  · rintro ⟨token, valid, ⟨_, vs, sel, _, lines, count⟩, pad⟩
    cases values_iff.mpr sel
    exact ⟨⟨token, valid⟩, _, lines, count, _, pad, rfl, rfl⟩

private def install (n v : Octets) (s : Section) : Option Section := do
  let key := foldCase n
  let other := fun f : Field => foldCase f.name != key
  let f :: rest := s.dropWhile other | none
  return s.takeWhile other ++ {f with value := v} :: rest.filter other

private theorem install_skip {f : Field} (ne : ¬SameName f.name n) :
    install n v (f :: fs) = (install n v fs).map (f :: ·) := by
  simp [install, show foldCase f.name ≠ foldCase n from ne]
  split <;> rfl

private theorem install_iff : install n v s = some t ↔ Replaces n v s t := by
  constructor
  · induction s generalizing t with
    | nil => intro h; cases h
    | cons f fs ih =>
      by_cases same : SameName f.name n
      · intro h
        simp [install, show foldCase f.name = foldCase n from same] at h
        subst t
        exact .first same
      · rw [install_skip same, Option.map_eq_some_iff]
        rintro ⟨_, h, rfl⟩
        exact .later same (ih h)
  · intro h
    induction h with
    | @first f _ same => simp [install, show foldCase f.name = foldCase n from same]
    | later ne _ ih => rw [install_skip ne, ih]; rfl

/-- Replace in place only after the selected list alternative accepts
all lines and the combined member count. Other fields are untouched. -/
def coalesce (r : ListRegistry) (n : Octets) {d : ListAlternative}
    (declared : d ∈ r.lookup n) (sc : ListRule.Scanner d.member) (s : Section) :
    Option (Section × List d.Value) := do
  let (raw, xs) ← mergeList r n declared sc s
  return (← install n raw s, xs)

theorem coalesce_iff {r : ListRegistry} {d : ListAlternative} {xs : List d.Value}
    (declared : d ∈ r.lookup n) (sc : ListRule.Scanner d.member) :
    coalesce r n declared sc s = some (t, xs) ↔ Coalesces r n d s t xs := by
  simp [coalesce, Option.bind_eq_some_iff, mergeList_iff, install_iff, Coalesces]
  grind

end Http
