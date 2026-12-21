/-!
# ABNF languages (RFC 5234 §§2–3)

An input is a list of terminal numbers. The referring standard decides whether
these are octets, character codes, or another alphabet. Import Abnf.Notation
separately to read a block of rules during elaboration.
-/
namespace Abnf

inductive Expr where
  | empty
  | range (lo hi : Nat)
  | ref (name : String)
  | alt (left right : Expr)
  | seq (left right : Expr)
  | rep (lo : Nat) (hi : Option Nat) (body : Expr)
  deriving BEq, Repr, Inhabited, DecidableEq

abbrev Word := List Nat
abbrev Grammar := List (String × Expr)

/-- A finite derivation of the entire word. Recursive references have no
implicit depth limit. Alternatives have no priority. Repetition counts
occurrences of the body, which may themselves consume no terminals. -/
inductive Derives (g : Grammar) : Expr → List Nat → Prop where
  | empty : Derives g .empty []
  | range : lo ≤ n → n ≤ hi → Derives g (.range lo hi) [n]
  | ref : g.lookup name = some e → Derives g e xs → Derives g (.ref name) xs
  | left : Derives g a xs → Derives g (.alt a b) xs
  | right : Derives g b xs → Derives g (.alt a b) xs
  | seq : Derives g a xs → Derives g b ys → Derives g (.seq a b) (xs ++ ys)
  | rep (parts : List (List Nat)) :
      lo ≤ parts.length → (∀ n, hi = some n → parts.length ≤ n) →
      (∀ xs ∈ parts, Derives g body xs) →
      Derives g (.rep lo hi body) parts.flatten

/-- RFC 5234 §2.1. Canonicalize ASCII rule names for lookup. -/
def canonical (name : String) := String.ofList (name.toList.map Char.toLower)

def Accepts (g : Grammar) (name : String) (word : List Nat) : Prop :=
  Derives g (.ref (canonical name)) word

/-- Each occurrence consumes one unit of both repetition bounds. -/
theorem after_one {lo count : Nat} {hi : Option Nat}
    (small : lo ≤ count + 1) (large : ∀ n, hi = some n → count + 1 ≤ n) :
    hi ≠ some 0 ∧ lo - 1 ≤ count ∧ ∀ n, hi.map Nat.pred = some n → count ≤ n := by
  refine ⟨fun h => by have := large 0 h; omega, by omega, ?_⟩
  intro n hn
  obtain ⟨m, h, rfl⟩ := Option.map_eq_some_iff.mp hn
  have := large m h
  rw [Nat.pred_eq_sub_one]
  omega

namespace Derives

theorem ref_iff (found : g.lookup name = some e) :
    Derives g (.ref name) xs ↔ Derives g e xs := by
  constructor
  · intro h
    cases h with
    | ref p q => cases p.symm.trans found; exact q
  · exact .ref found

theorem alt_iff :
    Derives g (.alt a b) xs ↔ Derives g a xs ∨ Derives g b xs := by
  constructor
  · intro h
    cases h with
    | left p => exact .inl p
    | right p => exact .inr p
  · exact Or.rec left right

theorem seq_iff :
    Derives g (.seq a b) xs ↔
      ∃ u v, Derives g a u ∧ Derives g b v ∧ u ++ v = xs := by
  constructor
  · intro h
    cases h with
    | seq p q => exact ⟨_, _, p, q, rfl⟩
  · rintro ⟨_, _, p, q, rfl⟩
    exact .seq p q

theorem rep_iff :
    Derives g (.rep lo hi body) xs ↔
      ∃ parts : List (List Nat), lo ≤ parts.length ∧ (∀ n, hi = some n → parts.length ≤ n) ∧
        (∀ w ∈ parts, Derives g body w) ∧ parts.flatten = xs := by
  constructor
  · intro h
    cases h with
    | rep parts a b c => exact ⟨parts, a, b, c, rfl⟩
  · rintro ⟨parts, a, b, c, rfl⟩
    exact .rep parts a b c

theorem range_iff :
    Derives g (.range lo hi) xs ↔ ∃ n, xs = [n] ∧ lo ≤ n ∧ n ≤ hi := by
  constructor
  · intro h
    cases h with
    | range p q => exact ⟨_, rfl, p, q⟩
  · rintro ⟨_, rfl, p, q⟩
    exact .range p q

/-- A characterization of a single word lifts to arbitrary repetition,
even when occurrences have different lengths or allow the empty word. -/
theorem star_map_iff (code : β → Nat) (spell : α → List β)
    (unit : ∀ w, Derives g e (w.map code) ↔ ∃ x, spell x = w) :
    Derives g (.rep 0 none e) (xs.map code) ↔ ∃ vs : List α, vs.flatMap spell = xs := by
  rw [rep_iff]
  constructor
  · rintro ⟨parts, lo, hi, each, eq⟩
    clear lo hi
    induction parts generalizing xs with
    | nil => exact ⟨[], by simpa using eq.symm⟩
    | cons w ws ih =>
      rw [List.flatten_cons] at eq
      obtain ⟨u, v, rfl, rfl, eqTail⟩ := List.append_eq_map_iff.mp eq
      obtain ⟨x, rfl⟩ := (unit u).mp (each _ List.mem_cons_self)
      obtain ⟨vs, rfl⟩ := ih (fun y h => each y (List.mem_cons_of_mem _ h)) eqTail.symm
      exact ⟨x :: vs, by simp⟩
  · rintro ⟨vs, rfl⟩
    refine ⟨vs.map (fun x => (spell x).map code), Nat.zero_le _, by simp, ?_, ?_⟩
    · rintro w hw
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hw
      exact (unit _).mpr ⟨x, rfl⟩
    · simp [List.flatMap_def, Function.comp_def]

theorem star_range_iff :
    Derives g (.rep 0 none (.range lo hi)) xs ↔ ∀ n ∈ xs, lo ≤ n ∧ n ≤ hi := by
  constructor
  · intro h n hn
    obtain ⟨parts, _, _, each, rfl⟩ := rep_iff.mp h
    obtain ⟨w, hw, hn⟩ := List.mem_flatten.mp hn
    obtain ⟨m, rfl, p, q⟩ := range_iff.mp (each w hw)
    obtain rfl := List.mem_singleton.mp hn
    exact ⟨p, q⟩
  · intro h
    refine rep_iff.mpr ⟨xs.map (fun n => [n]), Nat.zero_le _, by simp, ?_, by induction xs <;> simp_all⟩
    intro w hw
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hw
    exact .range (h m hm).1 (h m hm).2

end Derives
end Abnf
