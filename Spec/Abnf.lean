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

/-- Lift a reading to a whole ABNF repetition. Unlike a loop that has
to make progress, an ABNF derivation may include empty occurrences. -/
inductive Repeats (reads : List β → α → Prop) : List β → List α → Prop where
  | nil : Repeats reads [] []
  | cons : reads x a → Repeats reads y as → Repeats reads (x ++ y) (a :: as)

theorem Repeats.append (l : Repeats p s xs) (r : Repeats p t ys) :
    Repeats p (s ++ t) (xs ++ ys) := by
  induction l with
  | nil => exact r
  | cons a _ ih => simpa using cons a ih

/-- An element spelling and a semantic validity predicate suffice to
characterize the complete input without requiring unique decoding. -/
theorem Repeats.spells (spell : α → List β) (valid : α → Prop) :
    Repeats (fun x a => valid a ∧ x = spell a) s xs ↔
      (∀ a ∈ xs, valid a) ∧ s = xs.flatMap spell := by
  constructor
  · intro h
    induction h with
    | nil => simp
    | cons ha _ ih => exact ⟨List.forall_mem_cons.mpr ⟨ha.1, ih.1⟩, by simp [ha.2, ih.2]⟩
  · rintro ⟨ok, rfl⟩
    induction xs with
    | nil => exact .nil
    | cons a as ih =>
      obtain ⟨h, hs⟩ := List.forall_mem_cons.mp ok
      exact .cons ⟨h, rfl⟩ (ih hs)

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

/-- Pull a concatenation back to the caller's alphabet. The terminal
encoding need not be injective. -/
theorem seq_map_iff (code : β → Nat) {xs : List β} :
    Derives g (.seq a b) (xs.map code) ↔
      ∃ u v, Derives g a (u.map code) ∧ Derives g b (v.map code) ∧ u ++ v = xs := by
  rw [Derives.seq_iff]
  constructor
  · rintro ⟨_, _, p, q, eq⟩
    obtain ⟨u, v, rfl, rfl, rfl⟩ := List.append_eq_map_iff.mp eq
    exact ⟨u, v, p, q, rfl⟩
  · rintro ⟨u, v, p, q, rfl⟩
    exact ⟨_, _, p, q, List.map_append.symm⟩

/-- Pull an entire repetition back to the caller's alphabet with all
occurrence boundaries intact, including empty occurrences. -/
theorem rep_map_iff (code : β → Nat) {xs : List β} : Derives g (.rep lo hi e) (xs.map code) ↔
    ∃ parts : List (List β), lo ≤ parts.length ∧ (∀ n, hi = some n → parts.length ≤ n) ∧
      (∀ x ∈ parts, Derives g e (x.map code)) ∧ xs = parts.flatten := by
  rw [rep_iff]
  constructor
  · rintro ⟨words, lo, hi, each, eq⟩
    have lift : ∃ parts : List (List β), parts.map (List.map code) = words ∧
        xs = parts.flatten := by
      clear lo hi each
      induction words generalizing xs with
      | nil => exact ⟨[], rfl, by simpa using eq.symm⟩
      | cons w ws ih =>
        obtain ⟨u, v, rfl, rfl, rest⟩ := List.append_eq_map_iff.mp (List.flatten_cons.symm.trans eq)
        obtain ⟨us, heq, rfl⟩ := ih rest.symm
        exact ⟨u :: us, by simp [heq], rfl⟩
    obtain ⟨parts, rfl, rfl⟩ := lift
    exact ⟨parts, by simpa using lo, by simpa using hi,
      fun x hx => each _ (List.mem_map_of_mem hx), rfl⟩
  · rintro ⟨parts, lo, hi, each, rfl⟩
    refine ⟨parts.map (List.map code), by simpa, by simpa, ?_, List.map_flatten.symm⟩
    rintro _ hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    exact each x hx

/-- Lift an element interpretation through *bounded* ABNF repetition.
Even for a nullable element, the bounds count occurrences. -/
theorem repeats_iff (code : β → Nat) {p : List β → α → Prop} {s : List β}
    (one : ∀ w, Derives g e (w.map code) ↔ ∃ a, p w a) :
    Derives g (.rep lo hi e) (s.map code) ↔ ∃ xs, lo ≤ xs.length ∧
      (∀ n, hi = some n → xs.length ≤ n) ∧ Repeats p s xs := by
  rw [rep_map_iff]
  constructor
  · rintro ⟨parts, lower, upper, each, rfl⟩
    suffices ∃ xs, xs.length = parts.length ∧ Repeats p parts.flatten xs by
      obtain ⟨xs, len, ok⟩ := this
      exact ⟨xs, len.symm ▸ lower, by rw [len]; exact upper, ok⟩
    clear lower upper
    induction parts with
    | nil => exact ⟨[], rfl, .nil⟩
    | cons x xs ih =>
      obtain ⟨h, hs⟩ := List.forall_mem_cons.mp each
      obtain ⟨a, ha⟩ := (one _).mp h
      obtain ⟨as, len, has⟩ := ih hs
      exact ⟨a :: as, by simp [len], .cons ha has⟩
  · rintro ⟨xs, lower, upper, h⟩
    suffices ∃ parts : List (List β), parts.length = xs.length ∧
        (∀ x ∈ parts, Derives g e (x.map code)) ∧ s = parts.flatten by
      obtain ⟨parts, len, ok, eq⟩ := this
      exact ⟨parts, by rwa [len], by rwa [len], ok, eq⟩
    clear lower upper
    induction h with
    | nil => exact ⟨[], by simp⟩
    | cons ha _ ih =>
      obtain ⟨parts, len, ok, rfl⟩ := ih
      exact ⟨_ :: parts, by simp [len], List.forall_mem_cons.mpr ⟨(one _).mpr ⟨_, ha⟩, ok⟩, rfl⟩

/-- A characterization of a single word lifts to arbitrary repetition,
even when occurrences have different lengths or allow the empty word. -/
theorem star_map_iff (code : β → Nat) (spell : α → List β)
    (unit : ∀ w, Derives g e (w.map code) ↔ ∃ x, spell x = w) :
    Derives g (.rep 0 none e) (xs.map code) ↔ ∃ vs : List α, vs.flatMap spell = xs := by
  have reads (w) : Derives g e (List.map code w) ↔ ∃ x, True ∧ w = spell x := by
    simp [unit, eq_comm (a := w)]
  rw [repeats_iff code reads]
  simp only [Repeats.spells]
  simp [eq_comm (a := xs)]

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
