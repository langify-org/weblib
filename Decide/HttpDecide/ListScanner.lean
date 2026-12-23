import Http.ListInterpretation
import HttpDecide.Lexical
import HttpDecide.Quoted

/-!
# List member scanners
RFC 9110 §§5.6.1–5.6.4. An application may supply a scanner for a new
member grammar with these local prefix laws. A list parser need not
distinguish commas in the middle of that member.
-/

namespace Http

def Bounds.check (b : Bounds) (n : Nat) : Bool :=
  b.minimum ≤ n && b.maximum.all (n ≤ ·)

theorem Bounds.check_iff {b : Bounds} : b.check n ↔ b.Allows n := by
  simp [check, Allows, Option.all_eq_true]

namespace ListRule

/-- Operational hypotheses about one member, with no reference to
parsing a list. Grammars ambiguous at a boundary may require search. -/
structure Scanner (p : Octets → α → Prop) where
  scan : Octets → Option (α × Octets)
  sound : ∀ {s a t}, scan s = some (a, t) → ∃ x, Member p x a ∧ s = x ++ t
  complete : ∀ {x a t}, Member p x a → Boundary t → scan (x ++ t) = some (a, t)
  absent : ∀ {s}, Boundary s → scan s = none
  starts : ∀ {x a}, Member p x a → Stops wsp x

namespace Scanner

def token : Scanner TokenMember where
  scan := scanToken
  sound h := by
    obtain ⟨ok, _, eq⟩ := scanToken_iff.mp h
    exact ⟨_, ⟨ok.1, ok, rfl⟩, eq⟩
  complete h stop := by
    obtain ⟨_, ok, rfl⟩ := h
    exact scanToken_iff.mpr ⟨ok, stop.stops, rfl⟩
  absent := by
    intro s edge
    have cut := (edge.stops.split (x := []) (by simp)).1
    simpa [scanToken] using (show s.takeWhile tchar = [] from cut)
  starts := token_delimited.starts

def quoted : Scanner Quoted.Reads where
  scan := Quoted.scan
  sound h := by
    obtain ⟨ok, eq⟩ := Quoted.scan_iff.mp h
    exact ⟨_, ⟨by simp [Quoted.spell], ok, rfl⟩, eq⟩
  complete h _ := by
    obtain ⟨_, ok, rfl⟩ := h
    exact Quoted.scan_iff.mpr ⟨ok, rfl⟩
  absent := by
    intro s edge
    rcases edge with rfl | ⟨l, t, ok, rfl⟩
    · rfl
    cases l with
    | nil => rfl
    | cons b bs =>
      have ne : b ≠ 34 := by
        rintro rfl
        have := ok 34 List.mem_cons_self
        contradiction
      simp [Quoted.scan, ne]
  starts := quoted_delimited.starts

/-- A verified single-member scanner supplies the local hypothesis for
the specification's list uniqueness and merge-preservation theorems. -/
theorem delimited (sc : Scanner p) : Delimited p where
  starts := sc.starts
  cut := by
    intro x y a b u v hx hy hu hv eq
    cases a <;> cases b
    · rw [show x = [] from hx, show y = [] from hy] at eq
      exact ⟨rfl, eq⟩
    · rw [show x = [] from hx, List.nil_append] at eq
      have no := sc.absent hu
      rw [eq, sc.complete hy hv] at no
      contradiction
    · rw [show y = [] from hy, List.nil_append] at eq
      have no := sc.absent hv
      rw [← eq, sc.complete hx hu] at no
      contradiction
    · have ha := sc.complete hx hu
      rw [eq, sc.complete hy hv] at ha
      cases Option.some.inj ha
      exact ⟨rfl, rfl⟩

private def boundary (s : Octets) : Option (Option Octets) :=
  if s.isEmpty then some none
  else match s.dropWhile wsp with
    | [] => none
    | b :: bs => if b = 44 then some (some (bs.dropWhile wsp)) else none

private def Break (s : Octets) : Option Octets → Prop
  | none => s = []
  | some t => ∃ l r, OWS l ∧ OWS r ∧ Stops wsp t ∧ s = l ++ 44 :: (r ++ t)

private theorem Break.boundary (h : Break s next) : Boundary s := by
  cases next with
  | none => exact .inl h
  | some t =>
    obtain ⟨l, r, hl, _, _, eq⟩ := h
    exact .inr ⟨_, _, hl, eq⟩

private theorem boundary_iff : boundary s = some next ↔ Break s next := by
  constructor
  · rw [boundary]
    split
    · rename_i empty
      intro eq
      cases eq
      simpa [Break] using empty
    split
    · intro h; contradiction
    · rename_i b bs drop
      split
      · intro h
        cases h
        subst b
        refine ⟨s.takeWhile wsp, bs.takeWhile wsp, List.all_eq_true.mp List.all_takeWhile,
          List.all_eq_true.mp List.all_takeWhile, .drop _ _, ?_⟩
        rw [List.takeWhile_append_dropWhile, ← drop, List.takeWhile_append_dropWhile]
      · intro h; contradiction
  · cases next with
    | none =>
      rintro (rfl : s = [])
      rfl
    | some t =>
      rintro ⟨l, r, hl, hr, stop, rfl⟩
      rw [boundary, ite_eq_right (by simp), List.dropWhile_append_of_pos hl,
        List.dropWhile_cons_of_neg (by decide)]
      simp [(stop.split hr).2]

variable {p : Octets → α → Prop}

private def optional (sc : Scanner p) (s : Octets) : Option α × Octets :=
  match sc.scan s with
  | none => (none, s)
  | some (a, t) => (some a, t)

private def step (sc : Scanner p) (s : Octets) : Option (Option α × Option Octets) :=
  let (a, rest) := sc.optional s
  (boundary rest).map fun next => (a, next)

private theorem step_iff {sc : Scanner p} :
    sc.step s = some (a, next) ↔ ∃ x t, Optional p x a ∧ Break t next ∧ s = x ++ t := by
  constructor
  · simp only [step, optional]
    cases e : sc.scan s with
    | none =>
      simp [Option.map_eq_some_iff, boundary_iff]
      rintro ok rfl
      exact ⟨[], rfl, s, ok, rfl⟩
    | some pair =>
      obtain ⟨v, t⟩ := pair
      obtain ⟨x, member, eq⟩ := sc.sound e
      simp [Option.map_eq_some_iff, boundary_iff]
      rintro ok rfl
      exact ⟨x, member, t, ok, eq⟩
  · rintro ⟨x, t, opt, br, rfl⟩
    cases a with
    | none =>
      simp [step, optional, show x = [] from opt, sc.absent br.boundary, boundary_iff.mpr br]
    | some a =>
      simp [step, optional, sc.complete opt br.boundary, boundary_iff.mpr br]

private theorem shorter (sc : Scanner p) (ok : sc.step s = some (a, some t)) :
    t.length < s.length := by
  obtain ⟨x, _, _, ⟨l, r, _, _, _, rfl⟩, rfl⟩ := step_iff.mp ok
  simp
  omega

private def cost (v : Option α) : Nat := if v.isNone then 1 else 0

private def loop (sc : Scanner p) (s : Octets) (budget : Nat) (acc : List (Option α)) :
    Option (List (Option α)) :=
  match _h : sc.step s with
  | none => none
  | some (a, none) => if cost a ≤ budget then some (a :: acc).reverse else none
  | some (a, some t) =>
    if cost a ≤ budget then sc.loop t (budget - cost a) (a :: acc) else none
termination_by s.length
decreasing_by exact shorter sc _h

private theorem count (v : Option α) (vs) :
    (v :: vs).countP Option.isNone = cost v + vs.countP Option.isNone := by
  simp [List.countP_cons, cost, Nat.add_comm]

private theorem loop_sound (sc : Scanner p)
    (h : sc.loop s budget acc = some out) :
    ∃ parts, Separated (Optional p) s parts ∧ parts.countP Option.isNone ≤ budget ∧
      out = acc.reverse ++ parts := by
  induction s, budget, acc using loop.induct sc with
  | case1 => rw [loop] at h; split at h <;> grind
  | case2 s budget acc a step good =>
    obtain ⟨x, _, hx, e, rfl⟩ := step_iff.mp step
    simp only [Break] at e
    subst_vars
    refine ⟨[a], by simpa using Separated.last hx, by simpa [count, cost] using good, ?_⟩
    rw [loop] at h
    split at h <;> grind
  | case3 | case5 => rw [loop] at h; split at h <;> grind
  | case4 s budget acc a t step good ih =>
    have recCall : sc.loop t (budget - cost a) (a :: acc) = some out := by
      rw [loop] at h
      split at h <;> grind
    obtain ⟨parts, ok, size, eq⟩ := ih recCall
    obtain ⟨x, _, hx, ⟨l, r, hl, hr, _, rfl⟩, rfl⟩ := step_iff.mp step
    refine ⟨a :: parts, ?_, ?_, by simpa using eq⟩
    · simpa using Separated.more hx hl hr ok
    · rw [count]; omega

private theorem loop_complete (sc : Scanner p)
    (h : Separated (Optional p) s parts) (size : parts.countP Option.isNone ≤ budget) (acc) :
    sc.loop s budget acc = some (acc.reverse ++ parts) := by
  induction parts generalizing s budget acc with
  | nil => exact (h.nonempty rfl).elim
  | cons a parts ih =>
    rw [count] at size
    cases h with
    | @last x _ ok =>
      have step : sc.step s = some (a, none) :=
        step_iff.mpr ⟨s, [], ok, rfl, by simp⟩
      rw [loop]
      split <;> grind
    | @more x _ l r y _ ok hl hr tail =>
      have step : sc.step (x ++ l ++ 44 :: (r ++ y)) = some (a, some (y.dropWhile wsp)) := by
        refine step_iff.mpr ⟨x, _, ok, ⟨l, r ++ y.takeWhile wsp, hl,
          hr.append (List.all_eq_true.mp List.all_takeWhile), .drop _ _, rfl⟩, ?_⟩
        simp
      have rest := ih (budget := budget - cost a) (tail.drop_ows sc.starts)
        (by omega) (a :: acc)
      rw [loop]
      split <;> grind

/-- Scan all slots within a budget. The zero list is the one case
where an absent slot has no comma and costs nothing. -/
def slots (sc : Scanner p) (budget : Nat) (s : Octets) : Option (List (Option α)) :=
  if s.isEmpty then some [none] else sc.loop s budget []

private theorem empty_iff (h : Separated (Optional p) [] parts) : parts = [none] := by
  generalize eq : ([] : Octets) = s at h
  cases h with
  | @last x a opt =>
    cases a with
    | none => rfl
    | some => exact (opt.1 eq.symm).elim
  | more => simp at eq

private theorem charged (h : Separated (Optional p) s parts) (ne : s ≠ []) :
    vacancies parts = parts.countP Option.isNone := by
  cases h with
  | @last x a opt =>
    cases a with
    | none => exact (ne opt).elim
    | some => rfl
  | @more x a l r y as _ _ _ tail =>
    obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_ne_nil tail.nonempty
    cases a <;> rfl

theorem slots_iff {sc : Scanner p} : sc.slots budget s = some parts ↔
    Separated (Optional p) s parts ∧ vacancies parts ≤ budget := by
  rw [slots]
  split
  · rename_i empty
    obtain rfl := List.isEmpty_iff.mp empty
    constructor
    · intro eq
      cases eq
      exact ⟨.last rfl, Nat.zero_le _⟩
    · exact fun h => congrArg some (empty_iff h.1).symm
  · rename_i ne
    have nonempty : s ≠ [] := by simpa using ne
    constructor
    · intro h
      obtain ⟨xs, ok, size, rfl⟩ := sc.loop_sound h
      exact ⟨ok, (charged ok nonempty).symm ▸ size⟩
    · rintro ⟨ok, bound⟩
      rw [charged ok nonempty] at bound
      exact sc.loop_complete ok bound []

/-- Consume and ignore empty elements up to the configured limit, then
check the number of actual elements. -/
def receive (sc : Scanner p) (b : Bounds) (budget : Nat) (s : Octets) : Option (List α) := do
  let parts ← sc.slots budget s
  let xs := parts.filterMap id
  if b.check xs.length then some xs else none

theorem receive_iff {sc : Scanner p} :
    sc.receive b budget s = some xs ↔ Receives p b budget s xs := by
  simp [receive, Option.bind_eq_some_iff, slots_iff, Bounds.check_iff, Receives]
  constructor
  · rintro ⟨_, ⟨ok, size⟩, count, rfl⟩
    exact ⟨count, _, ok, size, rfl⟩
  · rintro ⟨count, _, ok, size, rfl⟩
    exact ⟨_, ⟨ok, size⟩, count, rfl⟩

/-- Diagnostic pass for a bounded input. Return the complete slot
layout before imposing any cardinality or tolerance. Unlike `receive`,
this may traverse an entire run of commas even on an over-budget list. -/
def inspect (sc : Scanner p) (s : Octets) : Option (List (Option α)) :=
  sc.slots (s.length + 1) s

theorem inspect_iff {sc : Scanner p} :
    sc.inspect s = some parts ↔ Separated (Optional p) s parts :=
  slots_iff.trans ⟨And.left, fun h => ⟨h, h.vacancies_le⟩⟩

theorem inspect_none_iff {sc : Scanner p} :
    sc.inspect s = none ↔ ¬∃ parts, Separated (Optional p) s parts := by
  simp only [← inspect_iff (sc := sc)]
  cases sc.inspect s <;> simp

/-- One inspection predicts success and the exact result under *every*
choice of cardinality and tolerance, including the sender endpoint. -/
theorem receive_of_inspect {sc : Scanner p} (h : sc.inspect s = some parts) :
    sc.receive b budget s = some xs ↔
      b.Allows xs.length ∧ vacancies parts ≤ budget ∧ parts.filterMap id = xs :=
  receive_iff.trans (sc.delimited.accepts_iff (inspect_iff.mp h))

/-- Check a spelling intended for transmission. -/
def sender (sc : Scanner p) (b : Bounds) (s : Octets) := sc.receive b 0 s

theorem sender_iff {sc : Scanner p} :
    sc.sender b s = some xs ↔ Sends p b s xs := receive_iff.trans receives_zero_iff

theorem accepts_sent (sc : Scanner p) (h : Sends p b s xs) (budget : Nat) :
    sc.receive b budget s = some xs := receive_iff.mpr (h.receive _)

end Scanner
end ListRule
end Http
