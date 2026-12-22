import Http.Fields
import Std.Time.Date

/-!
# UTC dates (RFC 9110, June 2022, §§5.6.7, 6.6.1 and 10.2.3)

Use the same Gregorian calendar as FullDate. HTTP has different spellings
and also constrains the weekday. The receiver supplies its UTC clock and
the days on which a leap second is admitted. Time zones are never local.
-/
namespace Http

namespace Grammar

def literal (s : String) : Rule Unit :=
  s.toList.foldr (fun c p => right (char c) p) (.pure ())

def insensitive (s : String) : Rule Unit :=
  s.toList.foldr (fun c p => right (.atom (fun x => x.toLower == c.toLower)) p) (.pure ())

def fixed (p : Rule α) : Nat → Rule (List α)
  | 0 => .pure []
  | n+1 => (p.pair (fixed p n)).map (fun (x,xs) => x :: xs)

def decimal (n : Nat) : Rule Nat :=
  (fixed (.atom Char.isDigit) n).map Abnf.Decimal.value

def sp : Rule Char := char ' '

/-- One-based indices for nonempty enumerations. -/
def enumeration (first : String) (rest : List String) : Rule Nat :=
  rest.zipIdx.foldl (fun r (s,n) => r.alt ((literal s).map fun _ => n+2))
    ((literal first).map fun _ => 1)

end Grammar

structure Timestamp where
  year : Nat
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Nat
  deriving Repr, DecidableEq

namespace Timestamp

/-- Ordered keys of the calendar components. Radices include the
possible leap second and a dummy slot for day zero. -/
def withinYear (t : Timestamp) :=
  (((t.month * 32 + t.day) * 24 + t.hour) * 60 + t.minute) * 61 + t.second

def key (t : Timestamp) := t.year * (13 * 32 * 24 * 60 * 61) + t.withinYear

def calendar (t : Timestamp) : Option Std.Time.PlainDate :=
  if hm : 1 ≤ t.month ∧ t.month ≤ 12 then
    if hd : 1 ≤ t.day ∧ t.day ≤ 31 then
      Std.Time.PlainDate.ofYearMonthDay? (.ofNat t.year) (.ofNat t.month hm) (.ofNat t.day hd)
    else none
  else none

abbrev LeapDays := Nat → Nat → Nat → Bool

def Valid (leap : LeapDays) (t : Timestamp) (weekday : Nat) : Prop :=
  1900 ≤ t.year ∧
    (∃ date, t.calendar = some date ∧ date.weekday.toOrdinal.val.toNat = weekday) ∧
    t.hour < 24 ∧ t.minute < 60 ∧
    (t.second < 60 ∨ (t.second = 60 ∧ t.hour = 23 ∧ t.minute = 59 ∧ leap t.year t.month t.day))

end Timestamp

inductive DateFormat where
  | imf | rfc850 | asctime
  deriving Repr, DecidableEq

/-- A spelling is kept distinct from the instant it denotes. -/
structure DateParts where
  format : DateFormat
  weekday : Nat
  stamp : Timestamp
  deriving Repr, DecidableEq

namespace Grammar

def shortDay := enumeration "Mon" ["Tue","Wed","Thu","Fri","Sat","Sun"]
def fullDay := enumeration "Monday" ["Tuesday","Wednesday","Thursday","Friday","Saturday","Sunday"]
def month := enumeration "Jan" ["Feb","Mar","Apr","May","Jun","Jul","Aug","Sep","Oct","Nov","Dec"]

def clockTime : Rule (Nat × Nat × Nat) :=
  (left (decimal 2) (char ':')).pair ((left (decimal 2) (char ':')).pair (decimal 2))

def zonedDate (obsolete : Bool) : Rule DateParts :=
  let weekday := left (if obsolete then fullDay else shortDay) (literal ", ")
  let sep := if obsolete then char '-' else sp
  let day := left (decimal 2) sep
  let mon := left month sep
  let year := left (decimal (if obsolete then 2 else 4)) sp
  let time := left clockTime (literal " GMT")
  (weekday.pair (day.pair (mon.pair (year.pair time)))).map fun (w,d,m,y,h,i,s) =>
    ⟨if obsolete then .rfc850 else .imf, w, ⟨y,m,d,h,i,s⟩⟩

def asctime : Rule DateParts :=
  let day := left ((decimal 2).alt (right sp (decimal 1))) sp
  let time := left clockTime sp
  ((left shortDay sp).pair ((left month sp).pair (day.pair (time.pair (decimal 4))))).map
    fun (w,m,d,(h,i,s),y) => ⟨.asctime,w,⟨y,m,d,h,i,s⟩⟩

def httpDate : Rule DateParts := ((zonedDate false).alt (zonedDate true)).alt asctime

end Grammar

namespace DateParts

def Syntax (s : String) (p : DateParts) := Grammar.Reads Grammar.httpDate s p

/-- Largest admissible year with the two received final digits. Compare
month, day and time at exactly 50 years, down to the second. -/
def horizon (now t : Timestamp) :=
  now.year + if now.withinYear < t.withinYear then 49 else 50

def Year (now : Timestamp) (p : DateParts) (y : Nat) : Prop :=
  if p.format = .rfc850 then
    y % 100 = p.stamp.year % 100 ∧ y ≤ horizon now p.stamp ∧ horizon now p.stamp < y + 100
  else y = p.stamp.year

theorem Year.unique (a : Year now p y) (b : Year now p z) : y = z := by
  unfold Year at *
  split at a <;> simp_all <;> omega

theorem Year.rollover (h : Year now p y) (short : p.format = .rfc850)
    (candidate : Nat) (same : candidate % 100 = p.stamp.year % 100)
    (late : horizon now p.stamp < candidate) (near : candidate < now.year + 100) :
    candidate = y + 100 ∧ y < now.year := by
  simp [Year, short] at h
  have bound : now.year ≤ horizon now p.stamp := by unfold horizon; split <;> omega
  omega

def Interprets (leap : Timestamp.LeapDays) (now : Timestamp) (p : DateParts)
    (t : Timestamp) : Prop :=
  ∃ y, Year now p y ∧ t = {p.stamp with year := y} ∧ t.Valid leap p.weekday

end DateParts

def HttpDate (leap : Timestamp.LeapDays) (now : Timestamp) (s : String) (t : Timestamp) : Prop :=
  ∃ p, DateParts.Syntax s p ∧ DateParts.Interprets leap now p t

/-- HTTP senders must use IMF-fixdate and the exact SP separators. -/
def DateProducer (leap : Timestamp.LeapDays) (s : String) (t : Timestamp) : Prop :=
  ∃ p, DateParts.Syntax s p ∧ p.format = .imf ∧ p.stamp = t ∧ t.Valid leap p.weekday

theorem DateProducer.accepted (h : DateProducer leap s t) (now : Timestamp) :
    HttpDate leap now s t := by
  obtain ⟨p,syn,fmt,rfl,valid⟩ := h
  exact ⟨p,syn,p.stamp.year,by simp [DateParts.Year,fmt],rfl,valid⟩

/-- Optional robustness for a non-HTTP source is controlled by the
field definition. It does not license generating another spelling. -/
def RobustDate (leap : Timestamp.LeapDays) (now : Timestamp) (allow : Bool)
    (extra : String → Option Timestamp) (s : String) (t : Timestamp) : Prop :=
  HttpDate leap now s t ∨
    (allow ∧ (¬∃ u, HttpDate leap now s u) ∧ extra s = some t)

/-- §6.6.1. Origin response header obligations. The status is a
three-digit HTTP status. A user agent can omit or send a request Date. -/
def OriginDate (clock : Bool) (status : Nat) (sent : Bool) : Prop :=
  (sent → clock) ∧ (clock → 200 ≤ status → status < 500 → sent)

def ClockAdvice (hasClock synchronized : Bool) : Prop := hasClock → synchronized

def DateAdvice (best : Timestamp) (sent : Option Timestamp) : Prop :=
  ∀ t, sent = some t → t = best

inductive DateState where
  | absent
  | invalid
  | present (stamp : Timestamp)
  deriving Repr, DecidableEq

structure Receipt where
  recorded : Option Timestamp
  header : DateState
  deriving Repr, DecidableEq

/-- A missing date is recorded at receipt. Supply it to a cache or on
forwarding. Replacing an invalid date is an independent permission. -/
inductive ReceivesDate : Option Timestamp → Bool → DateState → Receipt → Prop where
  | noClock : ReceivesDate none reuse input ⟨none,input⟩
  | missing : ReceivesDate (some now) false .absent ⟨some now,.absent⟩
  | append : ReceivesDate (some now) true .absent ⟨some now,.present now⟩
  | retain : ReceivesDate (some now) reuse (.present t) ⟨none,.present t⟩
  | invalid : ReceivesDate (some now) reuse .invalid ⟨none,.invalid⟩
  | replace : ReceivesDate (some now) reuse .invalid ⟨none,.present now⟩

inductive RetryAfter where
  | atTime (utc : Timestamp)
  | delay (seconds : Nat)
  deriving Repr, DecidableEq

def RetryAfter.Reads (leap : Timestamp.LeapDays) (now : Timestamp) (s : String) :
    RetryAfter → Prop
  | .atTime t => HttpDate leap now s t
  | .delay n => Abnf.Decimal.Represents s n

def RetryAfter.Elapsed (current : Timestamp) (secondsSinceReceipt : Nat) : RetryAfter → Prop
  | .atTime t => t.key ≤ current.key
  | .delay n => n ≤ secondsSinceReceipt

/-- Each timestamp is emitted with the canonical numeric field widths.
The relation also demands a complete valid IMF reading of the result. -/
def Timestamp.fixedWidth (size n : Nat) : String :=
  String.ofList (List.replicate (size - (toString n).length) '0') ++ toString n

def Timestamp.spelling (t : Timestamp) (wd : Nat) : String :=
  let two := fixedWidth 2
  let dn := ["Mon","Tue","Wed","Thu","Fri","Sat","Sun"][wd-1]?.getD ""
  let mn := ["Jan","Feb","Mar","Apr","May","Jun","Jul","Aug","Sep","Oct","Nov","Dec"][t.month-1]?.getD ""
  dn ++ ", " ++ two t.day ++ " " ++ mn ++ " " ++ fixedWidth 4 t.year ++ " " ++
    two t.hour ++ ":" ++ two t.minute ++ ":" ++ two t.second ++ " GMT"

def FormatsDate (leap : Timestamp.LeapDays) (t : Timestamp) (s : String) : Prop :=
  DateProducer leap s t ∧ ∃ date, t.calendar = some date ∧
    s = t.spelling date.weekday.toOrdinal.val.toNat

theorem FormatsDate.accepted (h : FormatsDate leap t s) (now : Timestamp) :
    HttpDate leap now s t := h.1.accepted now

/-- A request need not carry Date. If one is sent, the ordinary
timestamp generation requirements apply. -/
def RequestDate (leap : Timestamp.LeapDays) (field : Option String) (t : Timestamp) : Prop :=
  ∀ s, field = some s → DateProducer leap s t

def RetrySyntax (raw : String) : Prop :=
  (∃ p, DateParts.Syntax raw p) ∨ ∃ n, Abnf.Decimal.Represents raw n

inductive RetryMeaning where
  | unavailable | redirectMinimum | followUp
  deriving Repr, DecidableEq

def RetryAfter.Means (status : Nat) : RetryMeaning → Prop
  | .unavailable => status = 503
  | .redirectMinimum => 300 ≤ status ∧ status < 400
  | .followUp => status ≠ 503 ∧ ¬(300 ≤ status ∧ status < 400)

end Http
