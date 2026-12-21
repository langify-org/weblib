import Html.Name

/-!
# Duplicate attributes on one tag token

HTML §13.2.5.33 and §13.2.2. The input to `Resolves` has already undergone
name conversion. Values are supplied as opaque payloads for each occurrence.
A tokenizer continuing after a duplicate still processes its value, but the
value never appears on the emitted token.
-/
namespace Html

inductive Event where
  | keep (attr : Attribute)
  | duplicate (name : String)
  deriving DecidableEq, Repr

def kept : List Event → List Attribute
  | [] => []
  | .keep a :: es => a :: kept es
  | .duplicate _ :: es => kept es

def duplicates : List Event → List String
  | [] => []
  | .keep _ :: es => duplicates es
  | .duplicate name :: es => name :: duplicates es

/-- Each completed attribute name gives exactly one decision, in input order.
Only names already retained on this tag participate in the comparison. -/
inductive Resolves : List String → List Attribute → List Event → Prop where
  | nil : Resolves seen [] []
  | fresh : a.name ∉ seen → Resolves (a.name :: seen) xs es →
      Resolves seen (a :: xs) (.keep a :: es)
  | repeated : a.name ∈ seen → Resolves seen xs es →
      Resolves seen (a :: xs) (.duplicate a.name :: es)

def Recovery (xs : List Attribute) (es : List Event) : Prop :=
  Resolves [] (xs.map Attribute.normalized) es

namespace Resolves

variable {seen : List String} {xs : List Attribute} {es : List Event}

theorem unique (h : Resolves seen xs es) (g : Resolves seen xs fs) : es = fs := by
  induction h generalizing fs with
  | nil => cases g; rfl
  | fresh hn _ ih => cases g <;> first | contradiction | rw [ih (by assumption)]
  | repeated hn _ ih => cases g <;> first | contradiction | rw [ih (by assumption)]

theorem count (h : Resolves seen xs es) :
    (kept es).length + (duplicates es).length = xs.length := by
  induction h <;> simp [kept, duplicates] <;> omega

theorem distinct (h : Resolves seen xs es) :
    ((kept es).map Attribute.name).Nodup ∧
    ∀ n ∈ (kept es).map Attribute.name, n ∉ seen := by
  induction h with
  | nil => simp [kept]
  | repeated _ _ ih => exact ih
  | @fresh seen xs es a hn _ ih =>
    simp only [kept, List.map_cons, List.nodup_cons, List.mem_cons]
    exact ⟨⟨fun ha => ih.2 _ ha (by simp), ih.1⟩, by
      rintro n (rfl | h)
      · exact hn
      · exact fun hs => ih.2 _ h (List.mem_cons_of_mem _ hs)⟩

/-- For any requested name, even when values differ, the output selects
precisely the first occurrence in the input (or none if absent). -/
theorem first (h : Resolves seen xs es) (n : String) (hn : n ∉ seen) :
    (kept es).find? (fun a => a.name == n) = xs.find? (fun a => a.name == n) := by
  induction h with
  | nil => rfl
  | @fresh seen xs es a _ _ ih =>
    by_cases he : a.name = n
    · simp [kept, he]
    · simp [kept, he, ih (by simp [Ne.symm he, hn])]
  | @repeated seen xs es a ha _ ih =>
    have he : a.name ≠ n := fun e => hn (e ▸ ha)
    simp [kept, he, ih hn]

theorem clean (h : Resolves seen xs es) :
    duplicates es = [] ↔ (xs.map Attribute.name).Nodup ∧
      ∀ n ∈ xs.map Attribute.name, n ∉ seen := by
  induction h with
  | nil => simp [duplicates]
  | fresh hn _ ih =>
    simp only [duplicates, ih, List.map_cons, List.nodup_cons, List.mem_cons]
    grind
  | repeated hn _ ih =>
    simp only [duplicates, List.map_cons, List.mem_cons]
    grind

theorem fixed (h : Resolves seen xs es) (hn : ∀ a ∈ xs, a.normalized = a) :
    (kept es).map Attribute.normalized = kept es := by
  induction h with
  | nil => rfl
  | fresh _ _ ih =>
    simp only [kept, List.map_cons]
    rw [hn _ (by simp), ih (fun a ha => hn a (by simp [ha]))]
  | repeated _ _ ih => exact ih (fun a ha => hn a (by simp [ha]))

theorem all_kept (h : Resolves seen xs es) (hd : duplicates es = []) :
    es = xs.map Event.keep := by
  induction h with
  | nil => rfl
  | fresh _ _ ih => rw [List.map_cons, ih hd]
  | repeated => contradiction

end Resolves

theorem Resolves.decision {seen : List String} {before after : List Attribute}
    {a : Attribute} {es : List Event} (h : Resolves seen (before ++ a :: after) es) :
    es[before.length]? = some
      (if a.name ∈ seen ∨ a.name ∈ before.map Attribute.name then .duplicate a.name else .keep a) := by
  induction before generalizing es seen with
  | nil =>
    cases h with
    | fresh hn _ => simp [hn]
    | repeated hn _ => simp [hn]
  | cons b bs ih =>
    cases h with
    | fresh hn rest =>
      simp only [List.length_cons, List.getElem?_cons_succ, ih rest, List.mem_cons, List.map_cons]
      grind
    | repeated hn rest =>
      simp only [List.length_cons, List.getElem?_cons_succ, ih rest, List.map_cons, List.mem_cons]
      grind

/-- The event at any position depends on the normalized names in the
strict prefix, independent of later attributes and all earlier values. -/
theorem Recovery.decision {before after : List Attribute} {a : Attribute} {es : List Event}
    (h : Recovery (before ++ a :: after) es) :
    es[before.length]? = some
      (if tokenKey a.name ∈ before.map (fun b => tokenKey b.name)
       then .duplicate (tokenKey a.name) else .keep a.normalized) := by
  unfold Recovery at h
  rw [List.map_append, List.map_cons] at h
  simpa [List.map_map, Function.comp_def, Attribute.normalized] using h.decision

/-- Running recovery on its own output preserves every attribute in order
and reports no further duplicate, even for malformed original names. -/
theorem Recovery.stable {xs es fs} (h : Recovery xs es) (g : Recovery (kept es) fs) :
    fs = (kept es).map Event.keep := by
  have norm := Resolves.fixed h (by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact b.normalized_fixed)
  unfold Recovery at g
  rw [norm] at g
  exact g.all_kept (g.clean.mpr (Resolves.distinct h))

/-- Correspondence of the author and tokenizer rules. For malformed input
NUL and a literal replacement character can collide after tokenization. -/
theorem Recovery.clean_iff {xs es} (r : Recovery xs es)
    (valid : ∀ a ∈ xs, ValidName a.name) : duplicates es = [] ↔ Unique xs := by
  have names : (xs.map Attribute.normalized).map Attribute.name =
      xs.map fun a => asciiKey a.name := by
    rw [List.map_map, List.map_inj_left]
    exact fun a h => tokenKey_eq (valid a h)
  rw [Resolves.clean r, names, unique_iff]
  simp

end Html
