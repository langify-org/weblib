import Http.IMF

/-!
# Parsing and formatting UTC dates
RFC 9110 §5.6.7. The grammar provides the parser and printer. Check
for oversized input before allocating an ABNF word. A clock and
UTC leap history are explicit, with no implicit host time zone.
-/

namespace Http.Date

private theorem length_bound (v : syntaxTree.Value) : (spell v).length ≤ 33 := by
  rw [spell, renderOctets, List.length_map]
  change Sum imf.Value (Sum rfc850.Value asctime.Value) at v
  rcases v with v | v | v
  · exact Nat.le_trans (Nat.le_of_eq (imf_length v)) (by decide)
  · exact (rfc850_length v).2
  · exact Nat.le_trans (Nat.le_of_eq (asctime_length v)) (by decide)

def parseTree (s : Octets) : Option syntaxTree.Value :=
  if (s.drop 33).isEmpty then syntaxTree.parse (s.map UInt8.toNat) else none

theorem parseTree_iff : parseTree s = some v ↔ s = spell v := by
  constructor
  · intro h
    unfold parseTree at h
    split at h
    · exact renderOctets_parse h
    · contradiction
  · rintro rfl
    have size : ((spell v).drop 33).isEmpty := by simp [List.drop_eq_nil_of_le (length_bound v)]
    rw [parseTree, ite_eq_left size, spell_word, syntaxTree.parse_render unambiguous]

def parseParts (s : Octets) : Option Parts := (parseTree s).map parts

theorem parseParts_iff : parseParts s = some p ↔ Reads s p := by
  simp only [parseParts, Option.map_eq_some_iff, parseTree_iff, Reads]

theorem parseParts_rejected : parseParts s = none ↔ ¬ Syntax "HTTP-date" s := by
  rw [← reads_iff]
  simp [← parseParts_iff]
  cases parseParts s <;> simp

private def past (now short : Nat) : Option Nat :=
  let last := (now - 1) / 100 * 100 + short % 100
  if last < now then some last
  else if 100 ≤ last then some (last - 100)
  else none

private theorem past_iff :
    past now short = some y ↔ y % 100 = short % 100 ∧ y < now ∧ now ≤ y + 100 := by
  unfold past
  dsimp only
  split
  · rw [Option.some.injEq]
    omega
  · split
    · rw [Option.some.injEq]
      omega
    · simp only [reduceCtorEq, false_iff]
      omega

def year (century : Century) (now : Timestamp) (p : Parts) : Option Nat :=
  if p.format = .rfc850 then
    let a := apparent century now p.stamp
    if horizon now p.stamp < a then past now.year p.stamp.year else some a
  else some p.stamp.year

theorem year_iff : year century now p = some y ↔ Year century now p y := by
  unfold year Year
  split
  · dsimp only
    split
    · exact past_iff
    · simp [eq_comm]
  · simp [eq_comm]

def isValid (table : Timestamp.LeapTable) (t : Timestamp) (w : Nat) : Bool :=
  1900 ≤ t.year && t.calendar.any (·.weekday.toNat == w) &&
  t.hour < 24 && t.minute < 60 && t.second < t.seconds table

theorem isValid_iff {t : Timestamp} : isValid table t w ↔ t.Valid table w := by
  simp [isValid, Timestamp.Valid, Option.any_eq_true, and_assoc]

def interpret (table : Timestamp.LeapTable) (century : Century) (now : Timestamp)
    (p : Parts) : Option Timestamp :=
  (year century now p).bind fun y =>
    let t := {p.stamp with year := y}
    if isValid table t p.weekday then some t else none

theorem interpret_iff : interpret table century now p = some t ↔ Interprets table century now p t := by
  simp only [interpret, Option.bind_eq_some_iff, year_iff]
  constructor
  · rintro ⟨y, yr, ok⟩
    split at ok
    · cases Option.some.inj ok
      exact ⟨yr, rfl, isValid_iff.mp (by assumption)⟩
    · contradiction
  · rintro ⟨yr, eq, valid⟩
    exact ⟨t.year, yr, by rw [← eq, ite_eq_left (isValid_iff.mpr valid)]⟩

def parse (table : Timestamp.LeapTable) (century : Century) (now : Timestamp)
    (s : Octets) : Option Timestamp :=
  (parseParts s).bind (interpret table century now)

theorem parse_iff : parse table century now s = some t ↔ Receives table century now s t := by
  simp only [parse, Option.bind_eq_some_iff, parseParts_iff, interpret_iff, Receives]

private def validUTC (table : Timestamp.LeapTable) (t : Timestamp) :=
  t.calendar.any fun date => isValid table t date.weekday.toNat

private theorem validUTC_iff : validUTC table t ↔ ∃ w, Timestamp.Valid table t w := by
  rw [validUTC, Option.any_eq_true]
  constructor
  · rintro ⟨_, _, h⟩
    exact ⟨_, isValid_iff.mp h⟩
  · rintro ⟨w, valid⟩
    obtain ⟨date, e, rfl⟩ := valid.2.1
    exact ⟨_, e, isValid_iff.mpr valid⟩

/-- Give standard spellings priority and validate even a fallback
instant against the supplied history of UTC adjustments. -/
def robust (table : Timestamp.LeapTable) (century : Century) (now : Timestamp)
    (extra : Octets → Option Timestamp) (s : Octets) : Option Timestamp :=
  parse table century now s <|> (extra s).filter (validUTC table)

theorem robust_iff : robust table century now extra s = some t ↔
    Robust table century now (fun x d => extra x = some d) s t := by
  simp only [robust, Robust, ← parse_iff]
  cases parse table century now s <;> simp [Option.filter_eq_some_iff, validUTC_iff]

/-- Produce IMF-fixdate only. Compute the weekday from the calendar. -/
def render (table : Timestamp.LeapTable) (t : Timestamp) : Option Octets :=
  t.calendar.bind fun date =>
    if ok : isValid table t date.weekday.toNat ∧ t.year < 10000 then
      some (spell (.inl (preferred (isValid_iff.mp ok.1) ok.2)))
    else none

theorem render_iff : render table t = some s ↔ Sends table s t := by
  simp only [render, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨date, _, h⟩
    split at h
    · cases Option.some.inj h
      exact preferred_sends _ _
    · contradiction
  · intro sent
    obtain ⟨width, w, valid⟩ := sent.writable
    obtain ⟨date, eq, rfl⟩ := valid.2.1
    refine ⟨_, eq, ?_⟩
    rw [dite_eq_left (And.intro (isValid_iff.mpr valid) width)]
    exact congrArg some ((preferred_sends valid width).unique sent)

theorem roundtrip (h : render table t = some s) (century : Century) (now : Timestamp) :
    parse table century now s = some t := parse_iff.mpr ((render_iff.mp h).receive century now)

end Http.Date
