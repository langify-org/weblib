import Http.Recovery
import HttpDecide.Fields

/-!
# Controlled recovery
RFC 9110 §5.5. The strict path rejects dangerous characters before
trimming. The replacement path substitutes one SP at a time. Neither
path strips a field name or decodes an octet as Unicode.
-/

namespace Http

/-- SP and HTAB only. -/
def trim (s : Octets) : Octets := ((s.dropWhile wsp).reverse.dropWhile wsp).reverse

theorem trim_iff : trim s = t ↔ Trimmed s t := by
  have left (x) : WithoutLeading x (x.dropWhile wsp) :=
    ⟨_, List.all_eq_true.mp List.all_takeWhile, .drop _ _, List.takeWhile_append_dropWhile.symm⟩
  have ok : Trimmed s (trim s) := by
    refine ⟨_, left s, ?_⟩
    rw [trim, List.reverse_reverse]
    exact left _
  exact ⟨fun eq => eq ▸ ok, ok.unique⟩

@[simp] theorem trim_valid (h : FieldValue s) : trim s = s := trim_iff.mpr h.trimmed

def sanitize (s : Octets) : Octets := s.map fun b => if dangerous b then 32 else b

theorem sanitize_iff : sanitize s = t ↔ Sanitizes s t := by
  constructor
  · rintro rfl
    induction s with
    | nil => exact .nil
    | cons b bs ih =>
      by_cases bad : dangerous b
      · simpa [sanitize, bad] using Sanitizes.replace bad ih
      · simpa [sanitize, bad] using Sanitizes.copy (Bool.eq_false_iff.mpr bad) ih
  · intro h
    induction h <;> simp_all [sanitize]

private def prepare (policy : DangerPolicy) (s : Octets) : Option Octets :=
  match policy with
  | .reject => if s.any dangerous then none else some s
  | .replace => some (sanitize s)

private theorem prepare_iff : prepare policy s = some clean ↔
    Sanitizes s clean ∧ (policy = .reject → clean = s) := by
  cases policy with
  | replace => simp [prepare, sanitize_iff]
  | reject =>
    constructor
    · intro h
      rw [prepare] at h
      split at h
      · contradiction
      · rename_i safe
        cases h
        exact ⟨.unchanged (by simpa using safe), fun _ => rfl⟩
    · rintro ⟨h, eq⟩
      have e := eq rfl
      subst clean
      simpa [prepare] using h.safe

/-- Return only a valid downstream field value. Invalid input with
other controls is rejected even when the three dangerous octets can
be repaired. -/
def process (policy : DangerPolicy) (s : Octets) : Option Octets := do
  let clean ← prepare policy s
  let t := trim clean
  if isFieldValue t then some t else none

theorem process_iff : process policy s = some t ↔ Processes policy .downstream s t := by
  simp [process, Processes, Destination.Permits, Option.bind_eq_some_iff, prepare_iff,
    isFieldValue_iff, ← trim_iff, and_assoc]
  grind

/-- Local use only. The caller must isolate any private syntax from
downstream HTTP processing. -/
def processLocal (policy : DangerPolicy) (accepts : Octets → Bool) (s : Octets) :
    Option Octets := do
  let clean ← prepare policy s
  let t := trim clean
  if isFieldValue t || accepts t then some t else none

theorem processLocal_iff : processLocal policy accepts s = some t ↔
    Processes policy (.isolated fun x => accepts x) s t := by
  simp [processLocal, Processes, Destination.Permits, Option.bind_eq_some_iff,
    prepare_iff, isFieldValue_iff, ← trim_iff, and_assoc]
  grind

/-- All-or-nothing extraction given already delimited names and spans. -/
def extract (policy : DangerPolicy) (fs : Section) : Option Section :=
  fs.mapM fun f => do
    guard (isToken f.name)
    let v ← process policy f.value
    return {f with value := v}

theorem extract_iff : extract policy fs = some gs ↔ Extracts policy fs gs := by
  induction fs generalizing gs with
  | nil =>
    constructor
    · intro eq; cases eq; exact .nil
    · intro h; cases h; rfl
  | cons f fs ih =>
    obtain ⟨name, raw⟩ := f
    simp [extract, List.mapM_cons, Option.bind_eq_some_iff, guard, isToken_iff, process_iff] at ih ⊢
    constructor
    · rintro ⟨_, ⟨token, v, value, rfl⟩, rest, ok, rfl⟩
      exact .line token value (ih.mp ok)
    · intro h
      cases h with
      | line token value rest => exact ⟨_, ⟨token, _, value, rfl⟩, _, ih.mpr rest, rfl⟩

end Http
