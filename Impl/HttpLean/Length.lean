import Http.Length
import HttpLean.Message

/-! RFC 9110 §8.6. The sole value is returned only after every
nonempty member has been interpreted with unbounded arithmetic. -/
namespace Http

theorem each_map_iff {f : α → β} {r : α → β → Prop}
    (one : ∀ {x y}, f x = y ↔ r x y) : xs.map f = ys ↔ Each r xs ys := by
  induction xs generalizing ys with
  | nil =>
    constructor
    · rintro rfl; exact .nil
    · intro h; cases h; rfl
  | cons x xs ih =>
    constructor
    · rintro rfl
      exact .cons (one.mp rfl) (ih.mp rfl)
    · intro h
      cases h with
      | cons a b => simp [one.mpr a, ih.mpr b]

namespace ContentLength

def parse (raw : String) := Abnf.Decimal.parse raw

theorem parse_iff : parse raw = some n ↔ Represents raw n := Abnf.Decimal.parse_iff

def members (p : Policy) (lines : List String) : Option (List String) :=
  if lines.all isFieldValue then
    let vs := (segments lines).map trim
    match p with
    | .strict => checked (lines.length == 1) lines
    | .repair => some vs
    | .recipient k => checked (vs.count "" ≤ k) (vs.filter (· != ""))
  else none

theorem members_iff : members p lines = some xs ↔ Members p lines xs := by
  unfold members Members
  cases p <;> simp [Slots, ← each_map_iff trim_iff, isFieldValue_iff, checked_iff,
    eq_comm (a := xs)] <;> grind

def agree : List String → Option Nat
  | [] => none
  | x :: xs => do
    let n ← parse x
    checked (xs.all (fun y => parse y == some n)) n

theorem agree_iff : agree xs = some n ↔ Agreement xs n := by
  cases xs <;> simp [agree, Agreement, Option.bind_eq_some_iff, checked_iff, parse_iff]

def read (p : Policy) (lines : List String) := (members p lines).bind agree

theorem read_iff : read p lines = some n ↔ Reads p lines n := by
  simp [read, Reads, Option.bind_eq_some_iff, members_iff, agree_iff]

theorem Reads.unique (a : Reads p ls n) (b : Reads p ls m) : n = m :=
  Option.some.inj ((read_iff.mpr a).symm.trans (read_iff.mpr b))

theorem read_conflict (values : members p ls = some xs) (a : x ∈ xs) (b : y ∈ xs)
    (hx : Represents x i) (hy : Represents y j) (diff : i ≠ j) : read p ls = none := by
  cases h : read p ls with
  | none => rfl
  | some k =>
    rw [read, values, Option.bind_some] at h
    exact False.elim (Agreement.no_conflict a b hx hy diff (agree_iff.mp h))

def forwards (p : Policy) (known : Option Nat) (lines : List String) (out : Option String) :=
  (p == .strict || p == .repair) &&
    match out with
    | none => lines.isEmpty
    | some raw => (read p lines).any fun n => parse raw == some n && known.all (· == n)

theorem forwards_iff : forwards p k ls out ↔ Forwards p k ls out := by
  cases out <;> simp [forwards, Forwards, Option.any_eq_true, Option.all_eq_true,
    parse_iff, read_iff]

def request (enclosed : Nat) (field : Option String) :=
  field.all (fun raw => parse raw == some enclosed)

theorem request_iff : request n f ↔ Request n f := by
  simp [request, Request, Option.all_eq_true, parse_iff]

def requestAdvice (meaningful hasContent transfer provided : Bool) :=
  (!meaningful || transfer || provided) && (hasContent || meaningful || !provided)

theorem requestAdvice_iff : requestAdvice m c t p ↔ RequestAdvice m c t p := by
  simp [requestAdvice, RequestAdvice]
  grind

namespace Context

def forbidden (c : Context) :=
  interim c.status || c.status == 204 || (c.method == "CONNECT" && successful c.status)

theorem forbidden_iff : forbidden c ↔ Forbidden c := by
  simp [forbidden, Forbidden, interim_iff, successful_iff, or_assoc]

def hypotheticalSize (c : Context) := c.method == "HEAD" || c.status == 304

theorem hypotheticalSize_iff : hypotheticalSize c ↔ Hypothetical c := by
  simp [hypotheticalSize, Hypothetical]

def expected (c : Context) : Option Nat :=
  if c.forbidden then none
  else if c.hypotheticalSize then c.hypothetical else some c.enclosed

theorem expected_iff : expected c = some n ↔ Describes c n := by
  simp [expected, Describes, ← forbidden_iff, ← hypotheticalSize_iff]
  split <;> simp_all <;> grind

def response (c : Context) (field : Option String) :=
  field.all fun raw => (parse raw).any fun n => c.expected == some n

theorem response_iff : response c f ↔ Response c f := by
  simp [response, Response, Option.all_eq_true, Option.any_eq_true, parse_iff, expected_iff]

def advice (c : Context) (transfer known sent : Bool) :=
  c.forbidden || c.hypotheticalSize || transfer || !known || sent

theorem advice_iff : advice c t k s ↔ Advice c t k s := by
  simp [advice, Advice, forbidden_iff, hypotheticalSize_iff]
  grind

end Context
end ContentLength
end Http
