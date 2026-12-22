import Http.Limits
import Http.Combination

/-!
# Size of a growing field section
RFC 9110 §§5.3–5.4. The default octet measures are monotone. It is
sound to refuse an oversized prefix immediately. With arbitrary local
measures this need not hold. Even for these measures, fitting a prefix
does not authorize applying a request.
-/

namespace Http

namespace Measure

/-- The concrete policy documented on `Measure`. -/
def octets : Measure := {}

/-- An absent group incurs no delimiter before its first value.
A present group of cost zero can still require a delimiter. -/
def previous (key : Octets) (vs : List Octets) : Option Nat :=
  if vs = [] then none else some (octets.value key vs)

def extend (key : Octets) (cost : Option Nat) (v : Octets) : Nat :=
  match cost with
  | none => v.length
  | some n => if key = bytes "set-cookie" then max n v.length else n + 2 + v.length

theorem value_snoc (key : Octets) (vs : List Octets) (v : Octets) :
    octets.value key (vs ++ [v]) = extend key (previous key vs) v := by
  cases vs <;> by_cases h : key = bytes "set-cookie" <;>
    simp [octets, previous, extend, List.foldl_append, h] <;> omega

theorem total_snoc (s : Section) (f : Field) :
    octets.total (s ++ [f]) = octets.total s + octets.line f := by simp [octets]

/-- The ordinary aggregate counts precisely the bytes of the comma-SP
view, including a final separator before an empty last line. This
equality of sizes confers no permission to replace any field lines. -/
theorem commaSP (regular : k ≠ bytes "set-cookie") (h : CommaSP vs out) :
    octets.value k vs = out.length := by
  obtain ⟨ne, rfl⟩ := h
  simp only [octets, ite_eq_right regular]
  induction vs with
  | nil => contradiction
  | cons v vs ih =>
    cases vs with
    | nil => simp
    | cons w ws =>
      specialize ih (by simp)
      rw [List.intercalate_cons_cons, List.length_append, List.length_append, ← ih]
      simp
      omega

/-- A limit on the Set-Cookie value is checked on every occurrence
independently. In particular no comma is charged between cookies. -/
theorem cookie_iff :
    Within cap (octets.value (bytes "set-cookie") vs) ↔ ∀ v ∈ vs, Within cap v.length := by
  have bound (n c : Nat) :
      vs.foldl (fun a v => max a v.length) n ≤ c ↔ n ≤ c ∧ ∀ v ∈ vs, v.length ≤ c := by
    induction vs generalizing n with
    | nil => simp
    | cons v vs ih => simp [ih, Nat.max_le, and_assoc]
  cases cap <;> simp [Within, octets, bound]

private theorem value_le (k : Octets) (vs : List Octets) (v : Octets) :
    octets.value k vs ≤ octets.value k (vs ++ [v]) := by
  rw [value_snoc]
  cases vs with
  | nil => simp [previous, extend, octets]
  | cons => simp [previous, extend]; split <;> omega

end Measure

namespace Limits
open Measure

private theorem fits_values {l : Limits} :
    l.Fits s ↔ Within l.total (l.measure.total s) ∧ (∀ f ∈ s, l.FitsLine f) ∧
      ∀ n, values n s ≠ [] →
        Within (l.value (foldCase n)) (l.measure.value (foldCase n) (values n s)) := by
  simp [Fits, ← values_iff]

theorem fits_snoc {l : Limits} (standard : l.measure = octets) (s : Section) (f : Field) :
    l.Fits (s ++ [f]) ↔
      l.Fits s ∧ l.FitsLine f ∧ Within l.total (octets.total s + octets.line f) ∧
      Within (l.value (foldCase f.name))
        (extend (foldCase f.name) (previous (foldCase f.name) (values f.name s)) f.value) := by
  rw [fits_values, fits_values, standard, total_snoc, ← value_snoc]
  constructor
  · rintro ⟨total, each, groups⟩
    have group := groups f.name
    simp only [values_append, values_cons, SameName, ite_true, values_nil] at group
    have final := group (by simp)
    refine ⟨⟨fun c eq => Nat.le_trans (Nat.le_add_right ..) (total c eq),
      fun g m => each g (List.mem_append_left _ m), ?_⟩, each f (by simp), total, final⟩
    intro n present
    by_cases h : SameName f.name n
    · rw [← h.values_eq, ← (show foldCase f.name = foldCase n from h)]
      exact fun c eq => Nat.le_trans (Measure.value_le ..) (final c eq)
    · simpa [values_cons, h, present] using groups n
  · rintro ⟨⟨_, each, groups⟩, line, total, final⟩
    refine ⟨total, ?_, ?_⟩
    · intro g m
      rcases List.mem_append.mp m with h | h
      · exact each g h
      · cases List.mem_singleton.mp h
        exact line
    intro n
    by_cases h : SameName f.name n
    · rw [← h.values_eq, ← (show foldCase f.name = foldCase n from h)]
      simpa [values_cons, SameName]
    · simpa [values_cons, h] using groups n

theorem Fits.prefix {l : Limits} (h : l.Fits (s ++ t)) (standard : l.measure = octets) :
    l.Fits s := by
  induction t generalizing s with
  | nil => simpa using h
  | cons f t ih =>
    rw [← List.singleton_append, ← List.append_assoc] at h
    exact ((fits_snoc standard _ _).mp (ih h)).1

/-- Precisely the prefixes admitting no acceptable continuation. -/
theorem overflow_iff {l : Limits} (standard : l.measure = octets) :
    ¬l.Fits s ↔ ∀ tail, ¬l.Fits (s ++ tail) :=
  ⟨fun h _ ok => h (ok.prefix standard), fun h => by simpa using h []⟩

end Limits
end Http
