import Http.Charset
import HttpDecide.MediaType
import HttpDecide.Names

/-!
# Sending, checking and comparing media types
RFC 9110 §§5.6.6 and 8.3.1–8.3.3. Validate the octets once before
printing. A duplicate check uses an ordered set, and comparison uses
merge sort over all significant occurrences.
-/

namespace Http

namespace Media

/-- Return the case-insensitive label only for a single occurrence.
Use `valuesFor` to distinguish duplicates from a missing parameter. -/
def charset (m : Media) : Option Octets :=
  match m.valuesFor (bytes "charset") with
  | [v] => some (foldCase v)
  | _ => none

theorem charset_iff : charset m = some label ↔ Charset.Label m label := by
  unfold charset Charset.Label
  split <;> simp_all

def uniqueNames (m : Media) : Bool := distinctNames (m.parameters.map (foldCase ∘ Prod.fst))

theorem uniqueNames_iff {m : Media} : m.uniqueNames ↔ m.UniqueNames := distinctNames_iff

private def le (a b : Octets × Octets) := decide ([a.1, a.2] ≤ [b.1, b.2])

private theorem sorted (ps) : (List.mergeSort ps le).Pairwise (fun a b => le a b = true) := by
  apply List.pairwise_mergeSort
  · intro a b c
    simp only [le, decide_eq_true_eq]
    exact List.le_trans
  · intro a b
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    exact List.le_total _ _

private theorem sort_iff {ps qs : List (Octets × Octets)} :
    ps.mergeSort le = qs.mergeSort le ↔ ps.Perm qs := by
  have p := ps.mergeSort_perm le
  have q := qs.mergeSort_perm le
  constructor
  · intro eq
    rw [eq] at p
    exact p.symm.trans q
  · intro perm
    refine List.Perm.eq_of_pairwise ?_ (sorted ps) (sorted qs) (p.trans (perm.trans q.symm))
    intro a b _ _ x y
    have eq := List.le_antisymm (of_decide_eq_true x) (of_decide_eq_true y)
    simp at eq
    exact Prod.ext eq.1 eq.2

/-- A complete equality key for an application using this parameter
profile. Sorting is an implementation choice. Use `normalize` instead
when the original relative order of significant parameters is needed. -/
def key (r : ParameterRules) (m : Media) : Media :=
  ⟨m.toEssence.fold, (m.normalize r).parameters.mergeSort le⟩

theorem key_iff : key r x = key r y ↔ Equivalent r x y := by
  simp [key, Equivalent, sort_iff]

theorem key_equivalent (r : ParameterRules) (m : Media) : Equivalent r (key r m) m := by
  have perm := (m.normalize r).parameters.mergeSort_perm le
  exact (permute r perm.symm).1.symm.trans (equivalent_normalize r m)

@[simp] theorem key_idempotent (r : ParameterRules) (m : Media) :
    key r (key r m) = key r m :=
  key_iff.mpr (key_equivalent r m)

/-- This operation does not recover malformed duplicates by keeping one. -/
def equivalent (r : ParameterRules) (x y : Media) : Bool :=
  x.toEssence.fold == y.toEssence.fold &&
    (x.normalize r).parameters.mergeSort le == (y.normalize r).parameters.mergeSort le

theorem equivalent_iff : equivalent r x y ↔ Equivalent r x y := by
  simp [equivalent, Equivalent, sort_iff]

def encodable (m : Media) : Bool :=
  isToken m.type && isToken m.subtype &&
    m.parameters.all (fun a => isToken a.1 && a.2.all fieldOctet)

theorem encodable_iff_valid {m : Media} : m.encodable ↔ m.Encodable := by
  simp [encodable, Encodable, Essence.Valid, isToken_iff]

/-- Render a syntactically encodable media type. Registry requirements
and the policy for unknown or duplicate parameters are separate. -/
def render (m : Media) : Option Octets := if m.encodable then some m.encode.spell else none

theorem render_iff {m : Media} :
    m.render = some s ↔ m.Encodable ∧ s = m.encode.spell := by
  unfold render
  rw [← encodable_iff_valid]
  split <;> simp_all [eq_comm (a := s)]

theorem roundtrip (h : render m = some s) : parseMedia s = some m := by
  obtain ⟨ok, rfl⟩ := render_iff.mp h
  exact parseMedia_iff.mpr ok.represents

theorem rejected_iff {m : Media} : m.render = none ↔ ¬∃ s, Represents s m := by
  rw [← encodable_iff, ← encodable_iff_valid]
  simp [render]

end Media
end Http
