import Http.Print

/-!
# Comparing media types
RFC 9110 §§5.6.6, 8.3.1–8.3.3 and RFC 6838 §4.3. Compare normalized
attributes up to permutation. Keep raw order and multiplicity until a
consumer explicitly takes this view. It is not a duplicate-recovery rule.
-/

namespace Http

/-- A profile for the case and presence choices in §8.3.1. Media type
definitions with richer semantics can operate directly on `Media`. -/
inductive Comparison where
  | exact
  | insensitive
  | ignored
  deriving Repr, DecidableEq

/-- Arguments are a folded type/subtype and a folded parameter name. -/
abbrev ParameterRules := Essence → Octets → Comparison

namespace ParameterRules

/-- Conservative when no additional parameter semantics are available.
The HTTP case rules below still apply. -/
def standard : ParameterRules := fun _ _ => .exact

/-- A multipart boundary is significant and case sensitive (RFC 2045
§5.1, RFC 2046 §5.1.1). If a charset parameter matters, its name as a
character encoding is always matched case-insensitively (§8.3.2). -/
def comparison (r : ParameterRules) (essence : Essence) (name : Octets) : Comparison :=
  if essence.type = bytes "multipart" ∧ name = bytes "boundary" then .exact
  else if r essence name = .ignored then .ignored
  else if name = bytes "charset" then .insensitive
  else r essence name

/-- Normalize one occurrence. Do not look at the other parameters. -/
def interpret (r : ParameterRules) (e : Essence) (a : Octets × Octets) :
    Option (Octets × Octets) :=
  let k := foldCase a.1
  match r.comparison e k with
  | .exact => some (k, a.2)
  | .insensitive => some (k, foldCase a.2)
  | .ignored => none

theorem fixed (r : ParameterRules) (e a) :
    (r.interpret e a).bind (r.interpret e) = r.interpret e a := by
  cases h : r.comparison e (foldCase a.1) <;> simp [interpret, h]

theorem charset (r : ParameterRules) (e) (h : SameName x y) (ha : SameName a b)
    (k : SameName a (bytes "charset")) : r.interpret e (a, x) = r.interpret e (b, y) := by
  have key : foldCase a = bytes "charset" := k
  have other := (show foldCase a = foldCase b from ha).symm.trans key
  simp [interpret, key, other, comparison,
    show bytes "charset" ≠ bytes "boundary" by decide +kernel]
  by_cases z : r e (bytes "charset") = .ignored <;> simp [z, show foldCase x = foldCase y from h]

theorem boundary (r : ParameterRules) (sub value) (h : SameName name (bytes "boundary")) :
    r.interpret ⟨bytes "multipart", sub⟩ (name, value) = some (bytes "boundary", value) := by
  simp [interpret, comparison, show foldCase name = bytes "boundary" from h]

end ParameterRules

namespace Media

/-- Occurrences of one attribute, in source order, after removing the
syntactic quotes and escapes. In particular, `[[]]` differs from `[]`. -/
def valuesFor (m : Media) (name : Octets) : List Octets :=
  let k := foldCase name
  m.parameters.filterMap fun p => if foldCase p.1 = k then some p.2 else none

/-- A stable, ordered representative for names, values and presence.
It deliberately does not sort or coalesce occurrences. -/
def normalize (r : ParameterRules) (m : Media) : Media :=
  let e := m.toEssence.fold
  ⟨e, m.parameters.filterMap (r.interpret e)⟩

/-- Observational comparison for this profile. On duplicate input it
compares bags of occurrences, without giving either occurrence priority.
Use `UniqueNames` separately when requiring the registration constraint. -/
def Equivalent (r : ParameterRules) (m n : Media) : Prop :=
  m.toEssence.fold = n.toEssence.fold ∧
    (m.normalize r).parameters.Perm (n.normalize r).parameters

/-- Normalization acts on each parameter independently. A lookup commutes
with normalization up to just the comparison rule for the requested key. -/
theorem normalized_values (m : Media) (r : ParameterRules) (name : Octets) :
    (m.normalize r).valuesFor name =
      match r.comparison m.toEssence.fold (foldCase name) with
      | .exact => m.valuesFor name
      | .insensitive => (m.valuesFor name).map foldCase
      | .ignored => [] := by
  simp only [normalize, valuesFor, List.filterMap_filterMap, List.map_filterMap]
  induction m.parameters with
  | nil => cases r.comparison m.toEssence.fold (foldCase name) <;> rfl
  | cons a as ih =>
    rw [List.filterMap_cons, ih]
    by_cases eq : foldCase a.1 = foldCase name
    · cases e : r.comparison m.toEssence.fold (foldCase name) <;>
        simp [ParameterRules.interpret, eq, e]
    · cases e : r.comparison m.toEssence.fold (foldCase a.1) <;>
        cases r.comparison m.toEssence.fold (foldCase name) <;>
          simp [ParameterRules.interpret, eq, e]

/-- Even when names repeat, equivalence preserves all occurrences of
each significant parameter, including their multiplicities. -/
theorem Equivalent.values (h : Equivalent r m n) (name : Octets) :
    ((m.normalize r).valuesFor name).Perm ((n.normalize r).valuesFor name) :=
  h.2.filterMap _

@[simp] theorem normalize_idempotent (r : ParameterRules) (m : Media) :
    (m.normalize r).normalize r = m.normalize r := by
  simp [normalize, List.filterMap_filterMap, ParameterRules.fixed]

theorem Equivalent.refl (r : ParameterRules) (m : Media) : Equivalent r m m :=
  ⟨rfl, .refl _⟩

theorem Equivalent.symm (h : Equivalent r m n) : Equivalent r n m := ⟨h.1.symm, h.2.symm⟩

theorem Equivalent.trans (a : Equivalent r x y) (b : Equivalent r y z) : Equivalent r x z :=
  ⟨a.1.trans b.1, a.2.trans b.2⟩

theorem equivalent_normalize (r : ParameterRules) (m : Media) : Equivalent r (m.normalize r) m :=
  ⟨m.toEssence.fold_fold, by rw [normalize_idempotent]⟩

/-- Parameter order has no effect on comparison. A duplicate is still
a duplicate after reordering. -/
theorem permute (r : ParameterRules) {m : Media} (perm : m.parameters.Perm ps) :
    Equivalent r m {m with parameters := ps} ∧ (m.UniqueNames ↔ UniqueNames {m with parameters := ps}) :=
  ⟨⟨rfl, perm.filterMap _⟩, (perm.map _).nodup_iff⟩

theorem equivalent_iff_count :
    Equivalent r x y ↔ x.toEssence.fold = y.toEssence.fold ∧
      ∀ k v, (x.normalize r).parameters.count (k, v) = (y.normalize r).parameters.count (k, v) := by
  simp [Equivalent, List.perm_iff_count]

theorem Encodable.normalize (h : Encodable m) (r : ParameterRules) :
    Encodable (m.normalize r) := by
  refine ⟨⟨h.1.1.fold, h.1.2.fold⟩, ?_⟩
  intro a mem
  obtain ⟨p, hp, eq⟩ := List.mem_filterMap.mp mem
  obtain ⟨key, value⟩ := h.2 p hp
  have chars : ∀ b ∈ foldCase p.2, fieldOctet b := by
    have same : ∀ b : UInt8, fieldOctet b.toAsciiLower = fieldOctet b := by decide +kernel
    simpa [foldCase, same] using value
  unfold ParameterRules.interpret at eq
  dsimp only at eq
  split at eq <;> cases eq
  · exact ⟨key.fold, value⟩
  · exact ⟨key.fold, chars⟩

/-- A downstream sender can choose the normalized spelling without
changing the media meaning under the same parameter definitions. -/
theorem Encodable.transmit (h : Encodable m) (r : ParameterRules) :
    ∃ n, Represents (m.normalize r).encode.spell n ∧ Equivalent r n m :=
  ⟨_, (h.normalize r).represents, equivalent_normalize _ _⟩

private theorem interpreted_name {r : ParameterRules}
    (h : r.interpret e a = some b) : b.1 = foldCase a.1 := by
  unfold ParameterRules.interpret at h
  dsimp only at h
  split at h <;> cases h <;> rfl

theorem UniqueNames.normalized (h : UniqueNames m) (r : ParameterRules) :
    ((m.normalize r).parameters.map Prod.fst).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  rw [UniqueNames, List.Nodup, List.pairwise_map] at h
  refine h.filterMap _ ?_
  intro a a' ne b hb b' hb'
  rw [interpreted_name hb, interpreted_name hb']
  exact ne

theorem UniqueNames.normalize (h : UniqueNames m) (r : ParameterRules) :
    (m.normalize r).UniqueNames := by
  unfold UniqueNames
  have names : (m.normalize r).parameters.map (foldCase ∘ Prod.fst) =
      (m.normalize r).parameters.map Prod.fst := by
    apply List.map_congr_left
    intro v hv
    obtain ⟨_, _, e⟩ := List.mem_filterMap.mp hv
    simp [interpreted_name e]
  rw [names]
  exact h.normalized r

private theorem lookup_mem {ps : List (Octets × Octets)} (h : (ps.map Prod.fst).Nodup) :
    ps.lookup k = some v ↔ (k, v) ∈ ps := by
  induction ps with
  | nil => simp
  | cons a as ih =>
    obtain ⟨x, y⟩ := a
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp h
    by_cases eq : k = x
    · subst k
      have none : (x, v) ∉ as := fun m => absent (List.mem_map.mpr ⟨(x, v), m, rfl⟩)
      simp [none, eq_comm]
    · simp [List.lookup_cons, eq, show (k == x) = false by simpa, ih tail]

private theorem param_nodup {ps : List (Octets × Octets)} (h : (ps.map Prod.fst).Nodup) :
    ps.Nodup :=
  List.Pairwise.of_map Prod.fst (fun _ _ ne eq => ne (congrArg _ eq)) h

/-- With unique names, lookup by normalized key completely characterizes
the parameter part of equivalence. Without that premise a first-wins map
could identify distinct inputs. -/
theorem equivalent_iff_lookup (hx : UniqueNames x) (hy : UniqueNames y) :
    Equivalent r x y ↔ x.toEssence.fold = y.toEssence.fold ∧
      ∀ k, (x.normalize r).parameters.lookup k = (y.normalize r).parameters.lookup k := by
  have a := hx.normalized r
  have b := hy.normalized r
  rw [Equivalent, List.perm_ext_iff_of_nodup (param_nodup a) (param_nodup b)]
  apply and_congr_right
  intro _
  simp only [Prod.forall, ← lookup_mem a, ← lookup_mem b]
  constructor
  · exact fun all k => Option.ext (all k)
  · exact fun h k _ => by rw [h]

end Media
end Http
