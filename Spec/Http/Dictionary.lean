import Http.Order

/-!
# Extensible field interpretation
RFC 9110 §5.1. A field definition interprets a nonempty projection.
Recognition comes from the existence of such a definition. Defaults in
its absence can depend on the minor version.
-/

namespace Http

/-- Supply major-version-specific definitions and defaults. The first
line is explicit even when its value is empty. Unknown names have no
interpretation here and remain available in the raw section. -/
structure Dictionary (α : Type) where
  lookup : Nat → Octets → Option (Octets → List Octets → α)
  absent : Nat → Nat → Octets → α

namespace Dictionary

variable (d : Dictionary α)

/-- Advice to recognize the core names independent of support for a
particular minor version. A registration alone is not an interpreter. -/
def RecognizesCore (major : Nat) : Prop :=
  (d.lookup major (bytes "host")).isSome ∧ (d.lookup major (bytes "connection")).isSome

def read (major minor : Nat) (name : Octets) (s : Section) : Option α :=
  (d.lookup major (foldCase name)).map fun interpret =>
    match values name s with
    | [] => d.absent major minor (foldCase name)
    | x :: xs => interpret x xs

/-- §5.1 default scope of a field definition. Install one interpreter
for every major version except those explicitly named. On an exception
the old dictionary determines support, including possible non-support. -/
def define (name : Octets) (meaning : Octets → List Octets → α)
    (exceptOn : List Nat := []) : Dictionary α :=
  { d with lookup := fun major key =>
      if key = foldCase name ∧ major ∉ exceptOn then some meaning else d.lookup major key }

/-- Explicitly present data has the given meaning at all versions
in the definition's scope, including the empty single line. -/
theorem read_define (same : SameName n k) (seen : Selects k s (x :: xs))
    (applies : major ∉ exceptions) (meaning : Octets → List Octets → α) (minor : Nat) :
    (d.define n meaning exceptions).read major minor k s = some (meaning x xs) := by
  simp [define, read, show foldCase n = foldCase k from same, applies, values_iff.mpr seen]

theorem define_unchanged (unaffected : ¬SameName n k ∨ major ∈ exceptions)
    (meaning : Octets → List Octets → α) (minor s) :
    (d.define n meaning exceptions).read major minor k s = d.read major minor k s := by
  have h : ¬(foldCase k = foldCase n ∧ major ∉ exceptions) := by
    rintro ⟨eq, no⟩
    exact unaffected.elim (fun ne => ne eq.symm) no
  simp [define, read, h]

theorem stable (same : SameName n k) (seen : Selects n s (x :: xs)) (major i j : Nat) :
    d.read major i n s = d.read major j k s := by
  unfold read
  rw [← same.values_eq, values_iff.mpr seen, show foldCase n = foldCase k from same]

theorem reorder (h : SameFields fs gs) (major minor n) :
    d.read major minor n fs = d.read major minor n gs := by simp [read, h n]

/-- Recommended input to interpretation for recipients other than proxies. -/
def recognized (major : Nat) (fs : Fields) : Fields :=
  let keep := fun f : Field => (d.lookup major (foldCase f.name)).isSome
  ⟨fs.headers.filter keep, fs.trailers.filter keep⟩

def IgnoresUnknown (major : Nat) (use : Fields → β) (fs : Fields) : Prop :=
  use (d.recognized major fs) = use fs

theorem recognized_idempotent (major fs) :
    d.recognized major (d.recognized major fs) = d.recognized major fs := by
  simp [recognized, List.filter_filter]

/-- Filtering is enough to enforce the recommendation for any
subsequent application of the filtered fields, including trailers. -/
theorem ignores (major : Nat) (use : Fields → β) (fs) :
    d.IgnoresUnknown major (use ∘ d.recognized major) fs := by
  simp [IgnoresUnknown, recognized_idempotent]

theorem read_recognized (major minor n fs) :
    d.read major minor n (fs.filter fun f => (d.lookup major (foldCase f.name)).isSome) =
      d.read major minor n fs := by
  unfold read
  rw [values_filter (keep := fun k => (d.lookup major k).isSome)]
  cases d.lookup major (foldCase n) <;> simp

end Dictionary

def Fields.without (n : Octets) (fs : Fields) : Fields :=
  let keep := fun f : Field => foldCase f.name != foldCase n
  ⟨fs.headers.filter keep, fs.trailers.filter keep⟩

/-- §5.1. Contexts of use and permitted outcomes come from the
extension's semantics. An old recipient can still choose any outcome
that was permitted without the new field. A recipient that recognizes
the field might now have additional choices. -/
def SafeExtension (domain : Fields → Prop) (allows : Fields → α → Prop) (n : Octets) : Prop :=
  ∀ fs, domain fs → ∀ a, allows (fs.without n) a → allows fs a

theorem Dictionary.recognized_without (d : Dictionary α)
    (unknown : d.lookup major (foldCase n) = none) (fs) :
    d.recognized major (Fields.without n fs) = d.recognized major fs := by
  have filter (s : Section) :
      (s.filter (fun f => foldCase f.name != foldCase n)).filter
        (fun f => (d.lookup major (foldCase f.name)).isSome) =
      s.filter (fun f => (d.lookup major (foldCase f.name)).isSome) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro f _
    by_cases h : foldCase f.name = foldCase n <;> simp [h, unknown]
  simp [recognized, Fields.without, filter]

/-- Local compatibility composes over *all* unknown names in the two
sections, with arbitrary interleaving, case variants and repetitions.
The domain must permit erasure at each step. In particular it is not
enough to check each extension only on messages containing no others. -/
theorem Dictionary.safe_extension (d : Dictionary α) (major : Nat)
    {domain : Fields → Prop} {allows : Fields → β → Prop}
    (closed : ∀ n, d.lookup major (foldCase n) = none → ∀ fs, domain fs → domain (fs.without n))
    (safe : ∀ n, d.lookup major (foldCase n) = none → SafeExtension domain allows n)
    (msg : domain fs) (old : allows (d.recognized major fs) a) : allows fs a := by
  suffices ∀ names : List Octets,
      (∀ f ∈ fs.headers ++ fs.trailers, d.lookup major (foldCase f.name) = none → f.name ∈ names) →
      allows fs a by
    exact this ((fs.headers ++ fs.trailers).map Field.name)
      (fun _ mem _ => List.mem_map_of_mem mem)
  intro names
  induction names generalizing fs with
  | nil =>
    intro all
    have known (f) (mem : f ∈ fs.headers ++ fs.trailers) :
        (d.lookup major (foldCase f.name)).isSome := by
      rw [Option.isSome_iff_ne_none]
      exact fun eq => List.not_mem_nil (all f mem eq)
    have same : d.recognized major fs = fs := by
      unfold recognized
      dsimp only
      rw [List.filter_eq_self.mpr (fun f h => known f (List.mem_append_left _ h)),
        List.filter_eq_self.mpr (fun f h => known f (List.mem_append_right _ h))]
    rwa [same] at old
  | cons n names ih =>
    intro all
    by_cases u : d.lookup major (foldCase n) = none
    · apply safe n u _ msg
      apply ih (closed n u _ msg)
      · rwa [d.recognized_without u]
      intro f mem unknown
      simp only [Fields.without, ← List.filter_append, List.mem_filter] at mem
      exact (List.mem_cons.mp (all f mem.1 unknown)).resolve_left (by
        intro eq
        simp [eq] at mem)
    · apply ih msg old
      intro f mem unknown
      exact (List.mem_cons.mp (all f mem unknown)).resolve_left fun eq => u (eq ▸ unknown)

end Http
