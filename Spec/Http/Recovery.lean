import Http.Fields
import Http.Span

/-!
# Excluding outer whitespace and handling controls
RFC 9110 §5.5. A transport supplies already delimited name/value spans.
No byte can be decoded as Unicode or mistaken for a line delimiter here.
-/

namespace Http

/-- Remove a maximal run of SP/HTAB. -/
def WithoutLeading (s t : Octets) : Prop := ∃ x, OWS x ∧ Stops wsp t ∧ s = x ++ t

/-- Used when the HTTP version admits surrounding whitespace. No part
of an interior run can be removed by this relation. -/
def Trimmed (s t : Octets) : Prop := ∃ m, WithoutLeading s m ∧ WithoutLeading m.reverse t.reverse

theorem WithoutLeading.unique (a : WithoutLeading s x) (b : WithoutLeading s y) : x = y := by
  obtain ⟨_, px, sx, eq⟩ := a
  obtain ⟨_, py, sy, eq'⟩ := b
  exact (sx.unique sy px py (eq.symm.trans eq')).2

theorem Trimmed.unique (a : Trimmed s x) (b : Trimmed s y) : x = y := by
  obtain ⟨_, l, r⟩ := a
  obtain ⟨_, k, t⟩ := b
  cases l.unique k
  exact List.reverse_inj.mp (r.unique t)

theorem Trimmed.decompose (h : Trimmed s t) :
    ∃ l r, OWS l ∧ OWS r ∧ s = l ++ t ++ r := by
  obtain ⟨m, ⟨l, hl, _, rfl⟩, r, hr, _, eq⟩ := h
  have mEq := congrArg List.reverse eq
  simp at mEq
  exact ⟨l, r.reverse, hl, by simpa [OWS] using hr, by rw [mEq, List.append_assoc]⟩

theorem Trimmed.sublist (h : Trimmed s t) : t.Sublist s := by
  obtain ⟨l, r, _, _, rfl⟩ := h.decompose
  exact List.sublist_append_right _ _ |>.trans (List.sublist_append_left _ _)

theorem Trimmed.fieldValue (h : Trimmed s t) :
    FieldValue t ↔ ∀ b ∈ s, fieldOctet b := by
  have visible (b : UInt8) (allowed : fieldOctet b) (ne : wsp b = false) : fieldVChar b := by
    simpa [fieldOctet, ne] using allowed
  constructor
  · intro ok
    obtain ⟨l, r, left, right, rfl⟩ := h.decompose
    have white {x} (hx : OWS x) : ∀ b ∈ x, fieldOctet b :=
      fun b hb => by simp [fieldOctet, hx b hb]
    exact List.forall_mem_append.mpr
      ⟨List.forall_mem_append.mpr ⟨white left, ok.1⟩, white right⟩
  · intro allowed
    have ok := fun b hb => allowed b (h.sublist.subset hb)
    obtain ⟨m, ⟨_, _, l, _⟩, r, _, stop, eq⟩ := h
    have mid := congrArg List.reverse eq
    simp at mid
    refine ⟨ok, ?_, ?_⟩
    · intro b hb
      refine visible b (ok b (List.mem_of_mem_head? hb)) (l _ ?_)
      rw [mid, List.head?_append, hb]
      rfl
    · intro b hb
      exact visible b (ok b (List.mem_of_mem_getLast? hb))
        (stop b (by rwa [← List.getLast?_eq_head?_reverse]))

/-- Surrounding a valid value with any amount of OWS is undone exactly
by extraction. This also covers the empty or entirely white span. -/
theorem FieldValue.surround (h : FieldValue s) (x : OWS l) (y : OWS r) :
    Trimmed (l ++ s ++ r) s := by
  by_cases ne : s = []
  · subst s
    exact ⟨[], ⟨_, by simpa using x.append y, .nil, by simp⟩,
      [], by simp [OWS], .nil, rfl⟩
  have disjoint : ∀ b, fieldVChar b → wsp b = false := by decide +kernel
  refine ⟨s ++ r, ⟨l, x, ?_, List.append_assoc ..⟩,
    r.reverse, by simpa [OWS] using y, ?_, List.reverse_append⟩
  · intro b hb
    exact disjoint b (h.2.1 b (by cases s <;> simp_all))
  · intro b hb
    exact disjoint b (h.2.2 b (by rwa [List.getLast?_eq_head?_reverse]))

theorem FieldValue.trimmed (h : FieldValue s) : Trimmed s s := by
  simpa using h.surround (l := []) (r := []) (by simp [OWS]) (by simp [OWS])

/-- The non-rejection branch of the MUST for CR, LF and NUL.
Exactly one SP replaces each such octet, preserving all other bytes. -/
inductive Sanitizes : Octets → Octets → Prop where
  | nil : Sanitizes [] []
  | copy : dangerous b = false → Sanitizes s t → Sanitizes (b :: s) (b :: t)
  | replace : dangerous b → Sanitizes s t → Sanitizes (b :: s) (32 :: t)

theorem Sanitizes.unique (a : Sanitizes s x) (b : Sanitizes s y) : x = y := by
  induction a generalizing y <;> cases b <;> simp_all <;> solve_by_elim

theorem Sanitizes.safe (h : Sanitizes s t) : ∀ b ∈ t, dangerous b = false := by
  induction h with
  | nil => simp
  | copy ok _ ih => exact List.forall_mem_cons.mpr ⟨ok, ih⟩
  | replace _ _ ih => exact List.forall_mem_cons.mpr ⟨by decide, ih⟩

theorem Sanitizes.length (h : Sanitizes s t) : s.length = t.length := by
  induction h <;> simp_all

/-- Opaque data observed in encounter order, including repetitions. -/
def opaqueBytes (s : Octets) := s.filter (fun b => 128 ≤ b)

theorem Sanitizes.opaque (h : Sanitizes s t) : opaqueBytes s = opaqueBytes t := by
  unfold opaqueBytes
  induction h with
  | nil => rfl
  | copy _ _ ih => simp [List.filter_cons, ih]
  | replace bad _ ih =>
    have low : ∀ b, dangerous b → ¬ 128 ≤ b := by decide +kernel
    simp [low _ bad, ih]

theorem Trimmed.opaque (h : Trimmed s t) : opaqueBytes s = opaqueBytes t := by
  have empty {x} (ok : OWS x) : opaqueBytes x = [] := by
    have low : ∀ b, wsp b → ¬ 128 ≤ b := by decide +kernel
    exact List.filter_eq_nil_iff.mpr fun b m => by simpa using low b (ok b m)
  obtain ⟨l, r, left, right, rfl⟩ := h.decompose
  have a := empty left
  have b := empty right
  unfold opaqueBytes at a b ⊢
  rw [List.filter_append, List.filter_append, a, b, List.nil_append, List.append_nil]

inductive DangerPolicy where
  | reject
  | replace
  deriving Repr, DecidableEq

/-- Other invalid controls may be retained at a private sink. Its
owner supplies the admissible byte language and is responsible for
keeping the result away from downstream HTTP parsers. -/
inductive Destination where
  | downstream
  | isolated (accepts : Octets → Prop)

def Destination.Permits : Destination → Octets → Prop
  | .downstream, t => FieldValue t
  | .isolated accepts, t => FieldValue t ∨ accepts t

/-- One successful processing path. The danger check precedes trimming,
interpretation and any forwarding. Rejection is represented by absence
of a result for the chosen policy. Robust retention never licenses the
unmodified forwarding of other invalid control octets. -/
def Processes (policy : DangerPolicy) (dest : Destination) (s t : Octets) : Prop :=
  ∃ clean, Sanitizes s clean ∧ (policy = .reject → clean = s) ∧
    Trimmed clean t ∧ dest.Permits t

theorem Processes.unique (a : Processes policy dest s x) (b : Processes policy dest s y) :
    x = y := by
  obtain ⟨_, sa, _, ta, _⟩ := a
  obtain ⟨_, sb, _, tb, _⟩ := b
  cases sa.unique sb
  exact ta.unique tb

theorem Processes.safe (h : Processes policy dest s t) :
    ∀ b ∈ t, dangerous b = false := by
  obtain ⟨_, safe, _, trim, _⟩ := h
  exact fun b m => safe.safe b (trim.sublist.subset m)

theorem Processes.opaque (h : Processes policy dest s t) : opaqueBytes s = opaqueBytes t := by
  obtain ⟨_, safe, _, trim, _⟩ := h
  exact safe.opaque.trans trim.opaque

theorem Processes.reject_danger (h : Processes .reject dest s t) (m : b ∈ s) :
    dangerous b = false := by
  obtain ⟨_, safe, eq, _⟩ := h
  exact safe.safe _ (by rwa [eq rfl])

theorem Sanitizes.unchanged (safe : ∀ b ∈ s, dangerous b = false) : Sanitizes s s := by
  induction s with
  | nil => exact .nil
  | cons b bs ih =>
    obtain ⟨h, rest⟩ := List.forall_mem_cons.mp safe
    exact .copy h (ih rest)

theorem FieldValue.processes (h : FieldValue s) (policy : DangerPolicy) :
    Processes policy .downstream s s :=
  ⟨s, .unchanged fun _ m => h.no_danger m, fun _ => rfl, h.trimmed, h⟩

/-- All the lines of a section, in order. Rejecting a dangerous line
cannot be implemented by silently dropping just that line. -/
inductive Extracts (policy : DangerPolicy) : Section → Section → Prop where
  | nil : Extracts policy [] []
  | line : Token name → Processes policy .downstream raw v → Extracts policy fs gs →
      Extracts policy (⟨name, raw⟩ :: fs) (⟨name, v⟩ :: gs)

theorem Extracts.unique (h : Extracts policy fs gs) (k : Extracts policy fs hs) : gs = hs := by
  induction h generalizing hs with
  | nil => cases k; rfl
  | line _ p _ ih =>
    cases k with
    | line _ q rest => rw [p.unique q, ih rest]

/-- The whole projection is processed in place. This also relates
an empty value to the original line, even if its spelling was all OWS. -/
theorem Extracts.projection (h : Extracts policy fs gs) (n : Octets) (i : Nat) :
    Option.Rel (Processes policy .downstream) (values n fs)[i]? (values n gs)[i]? := by
  induction h generalizing i with
  | nil => exact .none
  | line _ p _ ih =>
    rw [values_cons, values_cons]
    split
    · cases i with
      | zero => exact .some p
      | succ i => exact ih i
    · exact ih i

theorem Extracts.of_valid (ok : ∀ f ∈ fs, f.Valid) (policy : DangerPolicy) :
    Extracts policy fs fs := by
  induction fs with
  | nil => exact .nil
  | cons f _ ih =>
    obtain ⟨⟨name, value⟩, rest⟩ := List.forall_mem_cons.mp ok
    exact .line name (value.processes policy) (ih rest)

theorem Extracts.valid (h : Extracts policy fs gs) : ∀ g ∈ gs, g.Valid := by
  induction h with
  | nil => simp
  | line name value _ ih =>
    obtain ⟨_, _, _, _, ok⟩ := value
    exact List.forall_mem_cons.mpr ⟨⟨name, ok⟩, ih⟩

theorem Extracts.names (h : Extracts policy fs gs) :
    fs.map Field.name = gs.map Field.name := by induction h <;> simp_all

theorem Extracts.opaque (h : Extracts policy fs gs) (n : Octets) :
    (values n fs).map opaqueBytes = (values n gs).map opaqueBytes := by
  induction h with
  | nil => rfl
  | line _ value _ ih =>
    rw [values_cons, values_cons]
    split <;> simp [ih, value.opaque]

end Http
