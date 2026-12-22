import Http.Date
import HttpLean.Target

/-! RFC 9110 §§5.6.7, 6.6.1, 10.2.3. Parse all three spellings,
resolve the century against a supplied clock, then validate in UTC. -/
namespace Http

def Timestamp.valid (leap : LeapDays) (t : Timestamp) (weekday : Nat) : Bool :=
  1900 ≤ t.year && t.calendar.any (·.weekday.toOrdinal.val.toNat == weekday) &&
  t.hour < 24 && t.minute < 60 &&
  (t.second < 60 || (t.second == 60 && t.hour == 23 && t.minute == 59 && leap t.year t.month t.day))

theorem Timestamp.valid_iff : Timestamp.valid leap t w ↔ Timestamp.Valid leap t w := by
  simp [valid, Valid, Option.any_eq_true, and_assoc]

def parseDate (s : String) := Grammar.parse Grammar.httpDate s

theorem parseDate_iff : p ∈ parseDate s ↔ DateParts.Syntax s p := Grammar.parse_iff

def DateParts.year (now : Timestamp) (p : DateParts) : Option Nat :=
  if p.format = .rfc850 then
    let limit := horizon now p.stamp
    let short := p.stamp.year % 100
    let candidate := (limit / 100) * 100 + short
    if candidate ≤ limit then some candidate
    else if 100 ≤ candidate then some (candidate - 100) else none
  else some p.stamp.year

theorem DateParts.year_iff : DateParts.year now p = some y ↔ DateParts.Year now p y := by
  unfold year Year
  split
  · dsimp only
    split
    · rw [Option.some.injEq]; omega
    · split
      · rw [Option.some.injEq]; omega
      · simp only [reduceCtorEq, false_iff]; omega
  · exact Option.some.injEq .. |>.to_iff |>.trans eq_comm

def DateParts.interpret (leap : Timestamp.LeapDays) (now : Timestamp) (p : DateParts) :
    Option Timestamp := do
  let y ← p.year now
  let t := {p.stamp with year := y}
  checked (t.valid leap p.weekday) t

theorem DateParts.interpret_iff :
    DateParts.interpret leap now p = some t ↔ DateParts.Interprets leap now p t := by
  simp [interpret, Interprets, Option.bind_eq_some_iff, year_iff, checked_iff, Timestamp.valid_iff]
  grind

def readDate (leap : Timestamp.LeapDays) (now : Timestamp) (s : String) :=
  (parseDate s).filterMap (DateParts.interpret leap now)

theorem readDate_iff : t ∈ readDate leap now s ↔ HttpDate leap now s t := by
  simp [readDate, HttpDate, List.mem_filterMap, parseDate_iff, DateParts.interpret_iff]

def dateProducer (leap : Timestamp.LeapDays) (s : String) (t : Timestamp) : Bool :=
  (parseDate s).any fun p => p.format == .imf && p.stamp == t && t.valid leap p.weekday

theorem dateProducer_iff : dateProducer leap s t ↔ DateProducer leap s t := by
  simp [dateProducer, DateProducer, parseDate_iff, Timestamp.valid_iff, and_assoc]

def robustDate (leap : Timestamp.LeapDays) (now : Timestamp) (allow : Bool)
    (extra : String → Option Timestamp) (s : String) : List Timestamp :=
  let ts := readDate leap now s
  if allow && ts.isEmpty then (extra s).toList else ts

theorem robustDate_iff : t ∈ robustDate leap now allow extra s ↔ RobustDate leap now allow extra s t := by
  simp only [robustDate, RobustDate, ← readDate_iff]
  cases readDate leap now s <;> cases allow <;> simp

def originDate (clock : Bool) (status : Nat) (sent : Bool) :=
  if clock then status < 200 || 500 ≤ status || sent else !sent

theorem originDate_iff : originDate c status sent ↔ OriginDate c status sent := by
  cases c <;> cases sent <;> simp [originDate, OriginDate] <;> omega

def clockAdvice (available synced : Bool) := !available || synced

theorem clockAdvice_iff : clockAdvice a s ↔ ClockAdvice a s := by
  cases a <;> simp [clockAdvice, ClockAdvice]

def dateAdvice (best : Timestamp) (sent : Option Timestamp) := sent.all (· == best)

theorem dateAdvice_iff : dateAdvice t s ↔ DateAdvice t s := by
  simp [dateAdvice, DateAdvice, Option.all_eq_true]

def receiveDate (clock : Option Timestamp) (reuse : Bool) (input : DateState) : List Receipt :=
  match clock, input with
  | some now, .absent => [⟨some now, if reuse then .present now else .absent⟩]
  | some now, .invalid => [⟨none,.invalid⟩, ⟨none,.present now⟩]
  | _, _ => [⟨none,input⟩]

theorem receiveDate_iff : out ∈ receiveDate clock reuse input ↔ ReceivesDate clock reuse input out := by
  constructor
  · cases clock <;> cases input <;> cases reuse <;> simp [receiveDate] <;>
      rintro (rfl | rfl) <;> constructor
  · intro h
    cases h <;> simp [receiveDate]

def retryAfter (leap : Timestamp.LeapDays) (now : Timestamp) (s : String) :=
  (readDate leap now s).map RetryAfter.atTime ++ (Abnf.Decimal.parse s).toList.map RetryAfter.delay

theorem retryAfter_iff : r ∈ retryAfter leap now s ↔ RetryAfter.Reads leap now s r := by
  cases r <;> simp [retryAfter, RetryAfter.Reads, readDate_iff, Abnf.Decimal.parse_iff]

def RetryAfter.elapsed (now : Timestamp) (waited : Nat) : RetryAfter → Bool
  | .atTime t => t.key ≤ now.key
  | .delay n => n ≤ waited

theorem RetryAfter.elapsed_iff : RetryAfter.elapsed now waited r ↔ RetryAfter.Elapsed now waited r := by
  cases r <;> simp [elapsed, Elapsed]

def formatDate (leap : Timestamp.LeapDays) (t : Timestamp) : Option String := do
  let d ← t.calendar
  let raw := t.spelling d.weekday.toOrdinal.val.toNat
  checked (dateProducer leap raw t) raw

theorem formatDate_iff : formatDate leap t = some s ↔ FormatsDate leap t s := by
  simp [formatDate, FormatsDate, Option.bind_eq_some_iff, checked_iff, dateProducer_iff]
  grind

def requestDate (leap : Timestamp.LeapDays) (field : Option String) (t : Timestamp) :=
  field.all (fun raw => dateProducer leap raw t)

theorem requestDate_iff : requestDate l f t ↔ RequestDate l f t := by
  simp [requestDate, RequestDate, Option.all_eq_true, dateProducer_iff]

def retrySyntax (raw : String) :=
  !(parseDate raw).isEmpty || (Abnf.Decimal.parse raw).isSome

theorem retrySyntax_iff : retrySyntax raw ↔ RetrySyntax raw := by
  simp [retrySyntax, RetrySyntax, ← parseDate_iff, Option.isSome_iff_exists, Abnf.Decimal.parse_iff]
  cases parseDate raw <;> simp

def RetryAfter.meaning (status : Nat) : RetryMeaning :=
  if status = 503 then .unavailable else if status / 100 = 3 then .redirectMinimum else .followUp

theorem RetryAfter.meaning_iff : RetryAfter.meaning s = m ↔ RetryAfter.Means s m := by
  unfold meaning
  split
  · cases m <;> simp_all [Means]
  · split <;> cases m <;> simp [Means] <;> omega

end Http
