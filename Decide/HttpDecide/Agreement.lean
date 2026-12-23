import Http.Agreement
import HttpDecide.ContentType

/-!
# Comparing complete Content-Type occurrences

RFC 9110 (June 2022), §§2.4 and 8.3. An optional diagnostic for
receivers considering recovery. The normal presentation path never
calls it. Neither a sender check nor a substitute for reading the
original section with `observe`.
-/

namespace Http.ContentType

private def usable (raw : Octets) : Option Media := do
  let m ← parseValue raw
  guard m.commonParameters
  return m

private theorem usable_iff : usable raw = some m ↔ Value raw m ∧ m.CommonParameters := by
  simp [usable, guard, Option.bind_eq_some_iff, parseValue_iff, Media.commonParameters_iff]

private def candidates (s : Section) := (lookupAll name s).filterMap usable

private theorem mem_candidates : n ∈ candidates s ↔ Candidate s n := by
  simp [candidates, Candidate, lookupAll_eq, usable_iff]

private theorem first_iff : (∃ ms, candidates s = m :: ms) ↔ FirstCandidate s m := by
  have unusable (v) : usable v = none ↔ ¬∃ n, Value v n ∧ n.CommonParameters := by
    simp only [← usable_iff]
    cases usable v <;> simp
  simp only [candidates, List.filterMap_eq_cons_iff, FirstCandidate, lookupAll_iff,
    unusable, usable_iff]
  constructor
  · rintro ⟨_, pre, a, post, sel, no, ok, _⟩
    exact ⟨pre, a, post, sel, no, ok⟩
  · rintro ⟨pre, a, post, sel, no, ok⟩
    exact ⟨_, pre, a, post, sel, no, ok, rfl⟩

/-- Return the earliest usable reading iff all usable occurrences
agree. Never invent a new value by joining the lines. -/
def agree (r : ParameterRules) (s : Section) : Option Media :=
  match candidates s with
  | [] => none
  | m :: ms =>
    let key := Media.key r m
    if ms.all (fun n => key == Media.key r n) then some m else none

theorem agree_iff :
    agree r s = some m ↔ Agreement r s m ∧ FirstCandidate s m := by
  simp only [agree, Agreement, ← first_iff, ← mem_candidates]
  cases candidates s with
  | nil => simp
  | cons a ms =>
    simp [Media.key_iff, List.all_eq_true]
    grind [Media.Equivalent.refl]

/-- Dropping the tie-breaker gives the exact success and failure
criterion, independently of how a receiver would choose a line. -/
theorem agree_possible :
    (agree r s).isSome ↔ ∃ m, Agreement r s m := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨m, ok⟩
    exact ⟨m, (agree_iff.mp ok).1⟩
  · rintro ⟨m, mem, all⟩
    have h := mem_candidates.mpr mem
    cases eq : candidates s with
    | nil => simp [eq] at h
    | cons a ms =>
      have first : Candidate s a := mem_candidates.mp (by simp [eq])
      exact ⟨a, agree_iff.mpr ⟨⟨first, fun _ hn => (all _ first).symm.trans (all _ hn)⟩,
        first_iff.mp ⟨_, eq⟩⟩⟩

end Http.ContentType
