import Std.Time.Date

/-!
# UTC timestamps
RFC 9110 §5.6.7 and RFC 5322 §3.3. The Gregorian calendar and weekday
come from Std.Time. The caller supplies the UTC clock and the history
of leap adjustments (see also RFC 3339 §5.7). A UTC second numbered
60 cannot occur at 12:00.
-/

namespace Http

structure Timestamp where
  year : Nat
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Nat
  deriving Repr, DecidableEq

namespace Timestamp

/-- Length of the last minute of a UTC day. Do not conflate an unknown
future leap adjustment with a rule of HTTP syntax. -/
inductive Adjustment where
  | negative
  | ordinary
  | positive
  deriving Repr, DecidableEq

def Adjustment.seconds : Adjustment → Nat
  | .negative => 59
  | .ordinary => 60
  | .positive => 61

abbrev LeapTable := Nat → Nat → Nat → Adjustment

def calendar (t : Timestamp) : Option Std.Time.PlainDate :=
  if hm : 1 ≤ t.month ∧ t.month ≤ 12 then
    if hd : 1 ≤ t.day ∧ t.day ≤ 31 then
      Std.Time.PlainDate.ofYearMonthDay? (.ofNat t.year) (.ofNat t.month hm) (.ofNat t.day hd)
    else none
  else none

def seconds (table : LeapTable) (t : Timestamp) : Nat :=
  if t.hour = 23 ∧ t.minute = 59 then (table t.year t.month t.day).seconds else 60

/-- Numbers 1–7 denote Monday through Sunday. The year bound of
the four-digit syntax is a separate question. -/
def Valid (table : LeapTable) (t : Timestamp) (weekday : Nat) : Prop :=
  1900 ≤ t.year ∧ (∃ date, t.calendar = some date ∧ date.weekday.toNat = weekday) ∧
    t.hour < 24 ∧ t.minute < 60 ∧ t.second < t.seconds table

theorem Valid.weekday (h : Valid table t w) (k : Valid table t v) : w = v := by
  obtain ⟨_, a, rfl⟩ := h.2.1
  obtain ⟨_, b, rfl⟩ := k.2.1
  cases Option.some.inj (a.symm.trans b)
  rfl

theorem Valid.bounds (h : Valid table t w) :
    1 ≤ w ∧ w ≤ 7 ∧ 1 ≤ t.month ∧ t.month ≤ 12 ∧ 1 ≤ t.day ∧ t.day ≤ 31 ∧ t.second ≤ 60 := by
  obtain ⟨_, ⟨d, ok, rfl⟩, _, _, second⟩ := h
  have week (k : Std.Time.Weekday) : 1 ≤ k.toNat ∧ k.toNat ≤ 7 := by cases k <;> decide
  have sec : t.seconds table ≤ 61 := by
    unfold seconds
    split
    · cases table t.year t.month t.day <;> decide
    · decide
  obtain ⟨lo, hi⟩ := week d.weekday
  unfold calendar at ok
  split at ok
  · split at ok <;> first | contradiction | omega
  · contradiction

theorem Valid.leap (h : Valid table t w) (extra : t.second = 60) :
    t.hour = 23 ∧ t.minute = 59 ∧ table t.year t.month t.day = .positive := by
  have limit := h.2.2.2.2
  rw [extra, seconds] at limit
  split at limit
  · rename_i atEnd
    cases adj : table t.year t.month t.day <;> simp_all [Adjustment.seconds]
  · omega

/-- Lexicographic order, independent of the century. -/
def withinYear (t : Timestamp) : List Nat := [t.month, t.day, t.hour, t.minute, t.second]

end Timestamp

namespace Date

inductive Format where
  | imf
  | rfc850
  | asctime
  deriving Repr, DecidableEq

/-- A projection of the typed spelling. The year component in the
obsolete RFC 850 form contains just its two digits. -/
structure Parts where
  format : Format
  weekday : Nat
  stamp : Timestamp
  deriving Repr, DecidableEq

/-- The source gives a condition on the *apparent* year. Supply
an initial century as context, separately from the prescribed
correction. Arguments are the clock and the received components. -/
abbrev Century := Timestamp → Timestamp → Nat

def apparent (century : Century) (now t : Timestamp) : Nat :=
  100 * century now t + t.year % 100

/-- Exactly fifty years ahead is still inside the limit. When the
within-year components are later, the final allowed year is +49. -/
def horizon (now t : Timestamp) : Nat :=
  now.year + if now.withinYear < t.withinYear then 49 else 50

/-- §5.6.7. A date apparently beyond the limit must use the most
recent past year with those digits. Four-digit years never roll. -/
def Year (century : Century) (now : Timestamp) (p : Parts) (y : Nat) : Prop :=
  if p.format = .rfc850 then
    let a := apparent century now p.stamp
    if horizon now p.stamp < a then
      y % 100 = p.stamp.year % 100 ∧ y < now.year ∧ now.year ≤ y + 100
    else y = a
  else y = p.stamp.year

theorem Year.unique (a : Year century now p y) (b : Year century now p z) : y = z := by
  unfold Year at *
  split at a <;> simp_all
  split at a <;> simp_all <;> omega

theorem Year.most_recent (h : Year century now p y) (short : p.format = .rfc850)
    (late : horizon now p.stamp < apparent century now p.stamp) :
    y < now.year ∧ y % 100 = p.stamp.year % 100 ∧
    ∀ z, z < now.year → z % 100 = p.stamp.year % 100 → z ≤ y := by
  simp [Year, short, late] at h
  exact ⟨h.2.1, h.1, by intro z _ _; omega⟩

/-- A useful profile chooses the first matching year at or after
the clock year as the apparent year. It avoids a discontinuity at
a century boundary. This initial choice is not prescribed by HTTP. -/
def upcoming : Century := fun now t =>
  now.year / 100 + if t.year % 100 < now.year % 100 then 1 else 0

theorem upcoming_near (now t : Timestamp) :
    now.year ≤ apparent upcoming now t ∧ apparent upcoming now t < now.year + 100 := by
  unfold apparent upcoming
  split <;> omega

theorem Year.window (short : p.format = .rfc850) :
    Year upcoming now p y ↔
      y % 100 = p.stamp.year % 100 ∧ y ≤ horizon now p.stamp ∧ horizon now p.stamp < y + 100 := by
  have near := upcoming_near now p.stamp
  have same : apparent upcoming now p.stamp % 100 = p.stamp.year % 100 := by
    unfold apparent
    omega
  have bound : now.year ≤ horizon now p.stamp ∧ horizon now p.stamp < now.year + 100 := by
    unfold horizon
    split <;> omega
  simp only [Year, short, ↓reduceIte]
  split <;> omega

def Interprets (table : Timestamp.LeapTable) (century : Century) (now : Timestamp) (p : Parts)
    (t : Timestamp) : Prop :=
  Year century now p t.year ∧ t = {p.stamp with year := t.year} ∧ t.Valid table p.weekday

theorem Interprets.unique (a : Interprets table century now p x)
    (b : Interprets table century now p y) : x = y := by
  exact a.2.1.trans ((congrArg (fun n => {p.stamp with year := n})
    (a.1.unique b.1)).trans b.2.1.symm)

end Date
end Http
