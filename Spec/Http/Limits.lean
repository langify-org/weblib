import Http.Order

/-!
# Header completion and size decisions
RFC 9110 §§5.3–5.4. The version-specific decoder emits a completion
event. Limits are local, including the choice of size accounting.
Applications supply the *actual observations* affected by any loss.
-/

namespace Http

/-- Additional control data first is advice, not a validity rule. -/
def ControlFirst (control : Octets → Bool) (s : Section) : Prop :=
  s.Pairwise fun a b => control (foldCase b.name) → control (foldCase a.name)

/-- Stable partition makes the advice compatible with the MUST on order. -/
def prioritize (control : Octets → Bool) (s : Section) : Section :=
  (s.filter fun f => control (foldCase f.name)) ++
    s.filter fun f => !control (foldCase f.name)

theorem prioritize_preserves (control : Octets → Bool) (s : Section) :
    SameFields (prioritize control s) s := by
  intro n
  rw [prioritize, values_append, values_filter, values_filter (keep := fun k => !control k)]
  cases control (foldCase n) <;> simp

theorem prioritize_controlFirst (control : Octets → Bool) (s : Section) :
    ControlFirst control (prioritize control s) := by
  have every {p : Field → Bool} {r : Field → Field → Prop}
      (ok : ∀ a b, p a → p b → r a b) (fs : Section) : (fs.filter p).Pairwise r := by
    induction fs with
    | nil => simp
    | cons f fs ih =>
      cases e : p f
      · simpa [e]
      · simp only [List.filter_cons_of_pos e, List.pairwise_cons]
        exact ⟨fun b m => ok f b e (List.mem_filter.mp m).2, ih⟩
  rw [ControlFirst, prioritize, List.pairwise_append]
  refine ⟨every ?_ _, every ?_ _, fun _ m _ _ _ => (List.mem_filter.mp m).2⟩
  · exact fun _ _ a _ _ => a
  · intro _ _ _ b v
    simp [v] at b

inductive HeaderEvent where
  | line (f : Field)
  | finish
  deriving Repr, DecidableEq

/-- §5.3. Evidence required to apply a request. The decoder is
responsible for emitting finish only at a section boundary. -/
inductive Complete : List HeaderEvent → Section → Prop where
  | finish : Complete [.finish] []
  | line : Complete es fs → Complete (.line f :: es) (f :: fs)

theorem Complete.prefix_free (h : Complete es fs) (k : Complete (es ++ tail) gs) :
    tail = [] ∧ fs = gs := by
  induction h generalizing gs with
  | finish =>
    cases tail with
    | nil => cases k; exact ⟨rfl, rfl⟩
    | cons => cases k
  | line _ ih =>
    cases k with
    | line next =>
      obtain ⟨rfl, rfl⟩ := ih next
      exact ⟨rfl, rfl⟩

/-- Lengths are computed from the lines actually received. The default
measures name and value octets, excluding transport overhead, and a
comma-SP view except for Set-Cookie, measured one line at a time.
A transport or field definition can supply another metric. -/
structure Measure where
  line : Field → Nat := fun f => f.name.length + f.value.length
  value : Octets → List Octets → Nat := fun name vs =>
    if name = bytes "set-cookie" then vs.foldl (fun n v => max n v.length) 0
    else (vs.map List.length).sum + 2 * (vs.length - 1)
  total : Section → Nat := fun fs => (fs.map fun f => f.name.length + f.value.length).sum

/-- §5.4 has no protocol-wide octet cap. A missing bound is unlimited.
Name-dependent policies see ASCII-folded keys. -/
structure Limits where
  measure : Measure := {}
  line : Octets → Option Nat := fun _ => none
  value : Octets → Option Nat := fun _ => none
  total : Option Nat := none

def Within (cap : Option Nat) (n : Nat) : Prop := ∀ max, cap = some max → n ≤ max

namespace Limits

def FitsLine (limits : Limits) (f : Field) : Prop :=
  Within (limits.line (foldCase f.name)) (limits.measure.line f)

/-- A group can be too large even when every individual line fits. -/
def Fits (limits : Limits) (s : Section) : Prop :=
  Within limits.total (limits.measure.total s) ∧ (∀ f ∈ s, limits.FitsLine f) ∧
    ∀ n vs, Selects n s vs → vs ≠ [] →
      Within (limits.value (foldCase n)) (limits.measure.value (foldCase n) vs)

theorem unlimited (s : Section) : Fits {} s := by simp [Fits, FitsLine, Within]

/-- Outcome of the size check alone, before authorization or other checks. -/
inductive Decision where
  | proceed (headers : Section)
  | respond (status : Nat)
  deriving Repr, DecidableEq

/-- A server MUST respond with an appropriate 4xx on overflow. The
selection within the class belongs to the server. Early refusal
requires that further lines cannot restore compliance. -/
inductive Checks (limits : Limits) (s : Section) : Decision → Prop where
  | fits : limits.Fits s → Checks limits s (.proceed s)
  | exceeds : ¬ limits.Fits s → 400 ≤ status → status < 500 → Checks limits s (.respond status)

theorem Checks.overflow (h : Checks limits s d) (bad : ¬ limits.Fits s) :
    ∃ status, d = .respond status ∧ 400 ≤ status ∧ status < 500 := by
  cases h with
  | fits => contradiction
  | exceeds _ lo hi => exact ⟨_, rfl, lo, hi⟩

/-- A release for application requires the complete request header
section. Earlier rejection remains possible outside this operation. -/
def Releases (limits : Limits) (es : List HeaderEvent) (d : Decision) : Prop :=
  ∃ s, Complete es s ∧ Checks limits s d

theorem Releases.no_early_apply (h : Releases limits es (.proceed s))
    (later : Complete (es ++ tail) t) : tail = [] ∧ s = t := by
  obtain ⟨_, done, ok⟩ := h
  cases ok with
  | fits => exact done.prefix_free later

/-- A client can only remove an oversized line, or a suffix of its
value. Neither a name change nor an edit to another line is implicit. -/
inductive Reduce (limits : Limits) : Section → Section → Prop where
  | discard : ¬ limits.FitsLine f → Reduce limits (pre ++ f :: post) (pre ++ post)
  | truncate : ¬ limits.FitsLine f → v <+: f.value → v ≠ f.value →
      Reduce limits (pre ++ f :: post) (pre ++ {f with value := v} :: post)

/-- §5.4 MAY. Supply the actual framing and response interpretations.
The two observations can have different result types. -/
def SafeLoss (limits : Limits) (framing : Section → α) (meaning : Section → β)
    (s t : Section) : Prop :=
  limits.Reduce s t ∧ framing s = framing t ∧ meaning s = meaning t

theorem Reduce.other_names (h : Reduce limits s t)
    (fits : ∀ f ∈ s, SameName f.name n → limits.FitsLine f) : values n s = values n t := by
  cases h with
  | discard bad | truncate bad _ _ =>
    have ne := mt (fits _ (by simp)) bad
    simp [values_cons, ne]

/-- Observations that depend only on protected names survive an edit
elsewhere. The protection condition can be discharged directly from
a limit policy with no cap for the relevant names. -/
theorem Reduce.safe_of_reads (change : Reduce limits s t)
    (protectedNames : List Octets)
    (fits : ∀ f ∈ s, ∀ n ∈ protectedNames, SameName f.name n → limits.FitsLine f)
    (frame : List (List Octets) → α) (interpret : List (List Octets) → β) :
    SafeLoss limits
      (fun fs => frame (protectedNames.map fun n => values n fs))
      (fun fs => interpret (protectedNames.map fun n => values n fs)) s t := by
  have eq : protectedNames.map (fun n => values n s) =
      protectedNames.map (fun n => values n t) :=
    List.map_congr_left fun n hn => change.other_names fun f hf => fits f hf n hn
  exact ⟨change, congrArg frame eq, congrArg interpret eq⟩

end Limits
end Http
