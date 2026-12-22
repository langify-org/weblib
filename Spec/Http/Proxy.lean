import Http.Grouping
import Http.Dictionary
import Http.Recovery

/-!
# Forwarding fields
RFC 9110 §§5.1, 5.3 and the Connection exception from §7.6.1.
Separate forwarding obligations from one stable filtering strategy.
This models the fields retained from a hop before any new local fields
are added. Transport, tunnels and request routing are outside the model.
-/

namespace Http

namespace Proxy

/-- Actual options read from this message. Absence and a present,
empty field are distinct even though neither nominates a name. -/
def Options (budget : Nat) (headers : Section) : Option (List Octets) → Prop
  | none => Selects (bytes "connection") headers []
  | some names => ∃ raw, Combined (bytes "connection") headers raw ∧
      ListRule.Receives ListRule.TokenMember {} budget raw names

/-- Changing the OWS at joins changes neither the available readings
nor the vacancy budget they need. -/
theorem options_some_iff : Options budget headers (some names) ↔
    ∃ raw, CommaSP (values (bytes "connection") headers) raw ∧
      ListRule.Receives ListRule.TokenMember {} budget raw names :=
  combined_receives_iff ListRule.token_delimited.starts ListRule.token_free

theorem Options.unique (a : Options i s xs) (b : Options j s ys) : xs = ys := by
  cases xs <;> cases ys
  · rfl
  · obtain ⟨_, join, _⟩ := options_some_iff.mp b
    exact (join.1 (values_iff.mpr a)).elim
  · obtain ⟨_, join, _⟩ := options_some_iff.mp a
    exact (join.1 (values_iff.mpr b)).elim
  · obtain ⟨_, ⟨_, rfl⟩, u⟩ := options_some_iff.mp a
    obtain ⟨_, ⟨_, rfl⟩, v⟩ := options_some_iff.mp b
    exact congrArg some (ListRule.token_delimited.unique u v)

/-- Configuration indexed by ASCII-folded names. A rewrite acts on
the actual field values in occurrence order. -/
inductive Directive where
  | pass
  | block
  | rewrite (edit : Octets → Option Octets)

abbrev Policy := Octets → Directive

def Nominated (opts : Option (List Octets)) (key : Octets) : Prop :=
  key = bytes "connection" ∨ key ∈ (opts.getD []).map foldCase

/-- §5.1 MUST. For an unknown, unmodified header from the incoming
section the outgoing values preserve both the order and the meaning
of the incoming occurrences. The field definition supplies the
end-to-end observation, even if this proxy cannot interpret it. -/
def ForwardsUnknown (d : Dictionary α) (major : Nat) (cfg : Policy)
    (observe : Octets → List Octets → β) (opts : Option (List Octets))
    (src dst : Section) : Prop :=
  ∀ f ∈ src, let k := foldCase f.name
    d.lookup major k = none → ¬ Nominated opts k → cfg k = .pass →
    let xs := values f.name src
    let ys := values f.name dst
    Groups xs ys ∧ observe k xs = observe k ys ∧ (k = bytes "set-cookie" → xs = ys)

/-- §7.6.1. Neither section may leak the old Connection fields. -/
def Stripped (opts : Option (List Octets)) (output : Fields) : Prop :=
  ∀ f ∈ output.headers ++ output.trailers, ¬ Nominated opts (foldCase f.name)

def Directive.apply : Directive → Octets → Option Octets
  | .pass => some
  | .block => fun _ => none
  | .rewrite edit => edit

/-- Exact one-line effect of a policy. Nominations override local edits. -/
def Effect (cfg : Policy) (opts : Option (List Octets)) (f : Field) (out : Option Octets) : Prop :=
  let key := foldCase f.name
  (Nominated opts key ∧ out = none) ∨ (¬ Nominated opts key ∧ (cfg key).apply f.value = out)

/-- One admissible strategy, keeping even inter-name order. -/
inductive Projects (cfg : Policy) (opts : Option (List Octets)) : Section → Section → Prop where
  | nil : Projects cfg opts [] []
  | drop : Effect cfg opts f none → Projects cfg opts fs gs → Projects cfg opts (f :: fs) gs
  | keep : Effect cfg opts f (some v) → Projects cfg opts fs gs →
      Projects cfg opts (f :: fs) ({f with value := v} :: gs)

/-- A configured rewrite or deletion acts on each selected value in
its old position. It can never reverse the surviving values. -/
theorem Projects.edited (h : Projects cfg opts src dst) (required : ¬ Nominated opts (foldCase n)) :
    values n dst = (values n src).filterMap (cfg (foldCase n)).apply := by
  induction h with
  | nil => rfl
  | @drop f _ _ effect _ ih =>
    rw [values_cons, ih]
    split
    · rename_i e
      unfold SameName at e
      simp [Effect, e, required] at effect
      simp [effect]
    · rfl
  | @keep f v _ _ effect _ ih =>
    rw [values_cons, values_cons, ih]
    split
    · rename_i e
      unfold SameName at e
      simp [Effect, e, required] at effect
      simp [effect]
    · rfl

theorem Projects.preserves (h : Projects cfg opts src dst) (required : ¬ Nominated opts (foldCase n))
    (pass : cfg (foldCase n) = .pass) : values n src = values n dst := by
  simp [h.edited required, pass, Directive.apply]

theorem Projects.forwards (h : Projects cfg opts src dst) (d : Dictionary α) (major : Nat)
    (observe : Octets → List Octets → β) : ForwardsUnknown d major cfg observe opts src dst := by
  intro f _ k _ req pass
  dsimp only
  rw [h.preserves (n := f.name) req pass]
  exact ⟨.refl _, rfl, fun _ => rfl⟩

theorem Projects.removed (h : Projects cfg opts src dst) (m : f ∈ dst) :
    ¬ Nominated opts (foldCase f.name) := by
  induction h with
  | nil => contradiction
  | drop _ _ ih => exact ih m
  | keep effect _ ih =>
    rcases List.mem_cons.mp m with rfl | tail
    · exact (effect.resolve_left fun h => by cases h.2).1
    · exact ih tail

/-- Parse the complete incoming Connection field before projecting
either headers or trailers. -/
def Relays (budget : Nat) (cfg : Policy) (src dst : Fields) : Prop :=
  ∃ opts, Options budget src.headers opts ∧
    Projects cfg opts src.headers dst.headers ∧ Projects cfg opts src.trailers dst.trailers

theorem Relays.conforms (h : Relays budget cfg src dst)
    (d : Dictionary α) (major : Nat) (observe : Octets → List Octets → β) :
    ∃ opts, Options budget src.headers opts ∧ Stripped opts dst ∧
      ForwardsUnknown d major cfg observe opts src.headers dst.headers := by
  obtain ⟨opts, read, headers, trailers⟩ := h
  refine ⟨opts, read, ?_, headers.forwards d major observe⟩
  intro f m
  exact (List.mem_append.mp m).elim headers.removed trailers.removed

/-- A checked, stable forwarding profile for *delimited* input spans.
§5.5 recovery applies to every incoming value before reading Connection.
Even a configured rewrite must produce syntactically safe output.
Separate obligations apply to field-specific contents and framing. -/
def Forwards (policy : DangerPolicy) (budget : Nat) (cfg : Policy) (raw dst : Fields) : Prop :=
  ∃ src : Fields, Extracts policy raw.headers src.headers ∧
    Extracts policy raw.trailers src.trailers ∧ Relays budget cfg src dst ∧
    ∀ f ∈ dst.headers ++ dst.trailers, f.Valid

/-- Even locally rewritten values satisfy the control-octet restriction. -/
theorem Forwards.safe (h : Forwards policy budget cfg raw dst)
    (m : f ∈ dst.headers ++ dst.trailers) (b : UInt8) (mem : b ∈ f.value) :
    dangerous b = false := by
  obtain ⟨_, _, _, _, ok⟩ := h
  exact (ok _ m).2.no_danger mem

/-- The same Connection reading controls both sections. Every untouched
occurrence has exactly the original opaque octets, at the same index
among occurrences of that name. -/
theorem Forwards.retained (h : Forwards policy budget cfg raw dst) :
    ∃ hs opts, Extracts policy raw.headers hs ∧ Options budget hs opts ∧
      Stripped opts dst ∧ ∀ n, ¬ Nominated opts (foldCase n) → cfg (foldCase n) = .pass →
        (values n raw.headers).map opaqueBytes = (values n dst.headers).map opaqueBytes ∧
        (values n raw.trailers).map opaqueBytes = (values n dst.trailers).map opaqueBytes := by
  obtain ⟨src, hh, ht, ⟨opts, read, ph, pt⟩, _⟩ := h
  refine ⟨_, opts, hh, read, ?_, ?_⟩
  · intro f m
    exact (List.mem_append.mp m).elim ph.removed pt.removed
  · intro n req pass
    rw [← ph.preserves req pass, ← pt.preserves req pass]
    exact ⟨hh.opaque n, ht.opaque n⟩

end Proxy
end Http
