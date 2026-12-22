import Http.Send

/-!
# Agreement under deletion of Content-Type occurrences

RFC 9110 (June 2022), §§2.4 and 8.3 give no universal repair for
repetitions. Consider receivers that may select any one usable whole
line. Which processing decisions can depend on that choice? This is
an analysis of that family of policies. It neither authorizes sending
repetitions nor covers splitting or splicing values across lines.
-/

namespace Http.ContentType

/-- Exactly the readings available to a receiver selecting a whole
occurrence with the common parameter checks. -/
def Candidate (s : Section) (m : Media) : Prop :=
  ∃ raw ∈ values name s, Value raw m ∧ m.CommonParameters

/-- This characterizes the family without prescribing an algorithm.
A reading can arise precisely by deleting lines until a strict
singleton check succeeds. No octet is synthesized by this repair. -/
theorem candidate_iff :
    Candidate s m ↔ ∃ t, t.Sublist s ∧ Generated ⟨t, []⟩ (some m) := by
  constructor
  · rintro ⟨v, mem, ok, params⟩
    obtain ⟨f, inSection, same, rfl⟩ := mem_values.mp mem
    exact ⟨[f], List.singleton_sublist.mpr inSection, .nil, ⟨_, .keep same .nil, ok⟩, params⟩
  · rintro ⟨t, sub, _, ⟨v, sel, ok⟩, params⟩
    have member : v ∈ values name t := by rw [values_iff.mpr sel]; simp
    obtain ⟨f, mem, same, rfl⟩ := mem_values.mp member
    exact ⟨_, mem_values.mpr ⟨f, sub.subset mem, same, rfl⟩, ok, params⟩

theorem Candidate.append : Candidate (s ++ t) m ↔ Candidate s m ∨ Candidate t m := by
  simp [Candidate, or_and_right, exists_or]

theorem Candidate.singleton (h : Indicates s m) :
    Candidate s n ↔ n = m ∧ m.CommonParameters := by
  obtain ⟨raw, sel, value⟩ := h
  constructor
  · rintro ⟨v, mem, read, params⟩
    obtain rfl : v = raw := by simpa [values_iff.mpr sel] using mem
    cases read.2.unique value.2
    exact ⟨rfl, params⟩
  · rintro ⟨rfl, params⟩
    exact ⟨raw, by simp [values_iff.mpr sel], value, params⟩

/-- A non-vacuous consensus. No usable occurrence and conflicting
occurrences both preclude agreement. The original section is retained. -/
def Agreement (r : ParameterRules) (s : Section) (m : Media) : Prop :=
  Candidate s m ∧ ∀ n, Candidate s n → Media.Equivalent r m n

theorem Agreement.apply (h : Agreement r s m) (other : Candidate s n)
    (handle : Media → α) (stable : ∀ a b, Media.Equivalent r a b → handle a = handle b) :
    handle m = handle n := stable _ _ (h.2 _ other)

/-- Separate checks on two nonempty groups suffice, provided their
representatives also agree. An unchecked middle occurrence matters,
even if the first and last agree. -/
theorem Agreement.append (left : Agreement r s x) (right : Agreement r t y) :
    (∃ m, Agreement r (s ++ t) m) ↔ Media.Equivalent r x y := by
  constructor
  · rintro ⟨_, _, all⟩
    exact (all _ (Candidate.append.mpr (.inl left.1))).symm.trans
      (all _ (Candidate.append.mpr (.inr right.1)))
  · intro eq
    refine ⟨x, Candidate.append.mpr (.inl left.1), ?_⟩
    intro n h
    exact (Candidate.append.mp h).elim (left.2 n) fun k => eq.trans (right.2 _ k)

/-- Agreement is exactly indistinguishability by all consumers of
the media semantics. For the converse it suffices to ask whether the
result belongs to one particular equivalence class. -/
theorem agreement_iff :
    Agreement r s m ↔ Candidate s m ∧
      ∀ (use : Media → Prop), (∀ a b, Media.Equivalent r a b → (use a ↔ use b)) →
        ∀ n, Candidate s n → (use m ↔ use n) := by
  constructor
  · exact fun h => ⟨h.1, fun _ respects _ hn => respects _ _ (h.2 _ hn)⟩
  · rintro ⟨ok, all⟩
    refine ⟨ok, fun n hn => ?_⟩
    have respects : ∀ a b, Media.Equivalent r a b →
        (Media.Equivalent r m a ↔ Media.Equivalent r m b) :=
      fun _ _ eq => ⟨fun h => h.trans eq, fun h => h.trans eq.symm⟩
    exact (all _ respects _ hn).mp (.refl _ _)

/-- A tie-breaker for implementations that choose the earliest usable line.
All returned media still carry their original parameter order. -/
def FirstCandidate (s : Section) (m : Media) : Prop :=
  ∃ pre v post, Selects name s (pre ++ v :: post) ∧
    (∀ raw ∈ pre, ¬∃ n, Value raw n ∧ n.CommonParameters) ∧ Value v m ∧ m.CommonParameters

end Http.ContentType
