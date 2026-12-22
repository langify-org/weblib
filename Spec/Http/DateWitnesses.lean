import Http.IMF

/-!
# Distinguishing cases for HTTP dates
RFC 9110 §5.6.7 and RFC 5322 §3.3. All spellings have grammar
derivations. Additional UTC and calendar obligations are visible.
-/

namespace Http.Witness
open Date

private theorem reading {s : Octets} {p : Parts}
    (ok : (syntaxTree.parse (s.map UInt8.toNat)).map parts = some p) : Reads s p := by
  obtain ⟨v, h, rfl⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨v, renderOctets_parse h, rfl⟩

/-- An explicit profile. With this clock, 2069 is only 43 years ahead.
The initial century matters. The weekday also agrees with 2069. -/
theorem two_digit_year (table : Timestamp.LeapTable) :
    Receives table upcoming ⟨2026,1,1,0,0,0⟩
      (bytes "Tuesday, 01-Jan-69 00:00:00 GMT") ⟨2069,1,1,0,0,0⟩ := by
  refine ⟨⟨.rfc850, 2, ⟨69,1,1,0,0,0⟩⟩, reading ?_, ?_, rfl, ?_⟩
  · decide +kernel
  · rw [Year.window rfl]
    decide +kernel
  · refine ⟨by decide, ⟨_, rfl, ?_⟩, by decide, by decide, ?_⟩
    · decide +kernel
    · simp [Timestamp.seconds]

/-- January 1, 2000 was Saturday. Grammar membership alone cannot
justify the corresponding UTC timestamp with a Sunday tag. -/
theorem wrong_weekday (table : Timestamp.LeapTable) (century : Century) (now : Timestamp) :
    Syntax "HTTP-date" (bytes "Sun Jan  1 00:00:00 2000") ∧
      ¬ ∃ t, Receives table century now (bytes "Sun Jan  1 00:00:00 2000") t := by
  have h : Reads (bytes "Sun Jan  1 00:00:00 2000") ⟨.asctime, 7, ⟨2000,1,1,0,0,0⟩⟩ :=
    reading (by decide +kernel)
  refine ⟨reads_iff.mp ⟨_, h⟩, ?_⟩
  rintro ⟨t, _, read, yr, eq, valid⟩
  cases h.unique read
  have y : t.year = 2000 := yr
  rw [y] at eq
  subst t
  obtain ⟨d, e, bad⟩ := valid.2.1
  have actual : (Timestamp.calendar ⟨2000,1,1,0,0,0⟩).map (·.weekday.toNat) = some 6 :=
    by decide +kernel
  change (Timestamp.calendar ⟨2000,1,1,0,0,0⟩) = some d at e
  rw [e, Option.map_some, bad] at actual
  contradiction

/-- The leap adjustment is an explicit premise about UTC, never
inferred from a permissive two-digit grammar. -/
theorem leap_second (table : Timestamp.LeapTable) (adj : table 2016 12 31 = .positive) :
    Sends table (bytes "Sat, 31 Dec 2016 23:59:60 GMT") ⟨2016,12,31,23,59,60⟩ := by
  refine ⟨⟨.imf, 6, ⟨2016,12,31,23,59,60⟩⟩, reading ?_, rfl, rfl,
    by decide, ⟨_, rfl, ?_⟩, by decide, by decide, ?_⟩
  · decide +kernel
  · decide +kernel
  · simp [Timestamp.seconds, adj, Timestamp.Adjustment.seconds]

end Http.Witness
