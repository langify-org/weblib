import Abnf

/-! Optional proof search for concrete examples. The bound limits recursion
along a branch. At the bound, consider two interpretations of an unknown
production. It may accept nothing (for a witness) or every prefix (for an
exclusion). The grammar itself never mentions the bound. -/
namespace Abnf

abbrev Word := List Nat

/-- Suffixes left after deriving a prefix. Keeping every result avoids
committing to the first matching alternative. -/
def search (limit : Word → List Word) (g : Grammar) : Nat → Expr → Word → List Word
  | 0, _, xs => limit xs
  | _+1, .empty, xs => [xs]
  | _+1, .range lo hi, n :: ns => if lo ≤ n ∧ n ≤ hi then [ns] else []
  | _+1, .range .., [] => []
  | k+1, .ref key, xs =>
    match g.lookup key with
    | some e => search limit g k e xs
    | none => []
  | k+1, .alt a b, xs => search limit g k a xs ++ search limit g k b xs
  | k+1, .seq a b, xs => (search limit g k a xs).flatMap (search limit g k b)
  | k+1, .rep lo hi e, xs =>
    (if lo = 0 then [xs] else []) ++
    (if hi = some 0 then [] else
      (search limit g k e xs).flatMap (search limit g k (.rep (lo-1) (hi.map Nat.pred) e)))

/-- Underestimate by finding no words beyond the depth bound. -/
abbrev suffixes := search (fun _ => [])

theorem sound (found : rest ∈ suffixes g n e input) :
    ∃ xs, input = xs ++ rest ∧ Derives g e xs := by
  induction n generalizing e input rest with
  | zero => simp [suffixes, search] at found
  | succ k ih =>
    cases e with
    | empty =>
      simp [suffixes, search] at found
      subst rest
      exact ⟨_, rfl, .empty⟩
    | range lo hi =>
      cases input with
      | nil => simp [suffixes, search] at found
      | cons x xs =>
        rw [suffixes, search] at found
        split at found
        · rename_i ok
          obtain rfl := List.mem_singleton.mp found
          exact ⟨_, rfl, .range ok.1 ok.2⟩
        · contradiction
    | ref =>
      rw [suffixes, search] at found
      split at found
      · rename_i eq
        obtain ⟨_, h, p⟩ := ih found
        exact ⟨_, h, .ref eq p⟩
      · contradiction
    | alt a b =>
      rw [suffixes, search, List.mem_append] at found
      rcases found with l | r
      · obtain ⟨_, h, p⟩ := ih l
        exact ⟨_, h, .left p⟩
      · obtain ⟨_, h, p⟩ := ih r
        exact ⟨_, h, .right p⟩
    | seq a b =>
      rw [suffixes, search, List.mem_flatMap] at found
      obtain ⟨_, l, r⟩ := found
      obtain ⟨xs, rfl, p⟩ := ih l
      obtain ⟨ys, rfl, q⟩ := ih r
      exact ⟨_, (List.append_assoc ..).symm, .seq p q⟩
    | rep lo hi body =>
      rw [suffixes, search, List.mem_append] at found
      rcases found with done | more
      · split at done
        · subst lo
          obtain rfl := List.mem_singleton.mp done
          exact ⟨_, rfl, .rep [] (by simp) (by simp) (by simp)⟩
        · contradiction
      · split at more
        · contradiction
        rename_i nonzero
        obtain ⟨_, l, r⟩ := List.mem_flatMap.mp more
        obtain ⟨xs, rfl, p⟩ := ih l
        obtain ⟨ys, rfl, q⟩ := ih r
        obtain ⟨parts, small, large, each, rfl⟩ := Derives.rep_iff.mp q
        refine ⟨_, (List.append_assoc ..).symm, .rep (xs :: parts) ?_ ?_ ?_⟩
        · simp only [List.length_cons]; omega
        · rintro n rfl
          have := large n.pred rfl
          simp only [List.length_cons]
          simp at nonzero
          rw [Nat.pred_eq_sub_one] at this
          omega
        · exact List.forall_mem_cons.mpr ⟨p, each⟩

/-- A single bound works for all suffixes and all larger search depths. -/
private def Eventually (g : Grammar) (e : Expr) (xs : Word) : Prop :=
  ∃ n, ∀ m ≥ n, ∀ rest, rest ∈ suffixes g m e (xs ++ rest)

/-- Each occurrence consumes one unit of both repetition bounds. -/
private theorem after_one {lo count : Nat} {hi : Option Nat}
    (small : lo ≤ count + 1) (large : ∀ n, hi = some n → count + 1 ≤ n) :
    hi ≠ some 0 ∧ lo - 1 ≤ count ∧ ∀ n, hi.map Nat.pred = some n → count ≤ n := by
  refine ⟨fun h => by have := large 0 h; omega, by omega, ?_⟩
  intro n hn
  obtain ⟨m, h, rfl⟩ := Option.map_eq_some_iff.mp hn
  have := large m h
  rw [Nat.pred_eq_sub_one]
  omega

private theorem repeated {parts : List Word}
    (small : lo ≤ parts.length) (large : ∀ n, hi = some n → parts.length ≤ n)
    (each : ∀ w ∈ parts, Eventually g e w) :
    Eventually g (.rep lo hi e) parts.flatten := by
  induction parts generalizing lo hi with
  | nil =>
    have : lo = 0 := by simpa using small
    subst lo
    refine ⟨1, ?_⟩
    rintro (_ | m) h rest
    · contradiction
    · simp [suffixes, search]
  | cons x parts ih =>
    obtain ⟨nonzero, lower, upper⟩ := after_one (count := parts.length) small large
    obtain ⟨a, p⟩ := each x List.mem_cons_self
    obtain ⟨b, q⟩ := ih lower upper
      (fun y h => each y (List.mem_cons_of_mem _ h))
    refine ⟨max a b + 1, ?_⟩
    rintro (_ | m) h rest
    · omega
    rw [suffixes, search, ite_eq_right nonzero, List.mem_append, List.flatten_cons, List.append_assoc]
    exact .inr (List.mem_flatMap.mpr ⟨_, p m (by omega) _, q m (by omega) rest⟩)

private theorem complete (h : Derives g e xs) : Eventually g e xs := by
  induction h with
  | empty =>
    refine ⟨1, ?_⟩
    rintro (_ | m) h rest
    · contradiction
    · simp [suffixes, search]
  | range p q =>
    refine ⟨1, ?_⟩
    rintro (_ | m) h rest
    · contradiction
    · simp [suffixes, search, p, q]
  | ref found _ ih =>
    obtain ⟨a, p⟩ := ih
    refine ⟨a + 1, ?_⟩
    rintro (_ | m) h rest
    · omega
    rw [suffixes, search, found]
    exact p m (by omega) rest
  | left _ ih | right _ ih =>
    obtain ⟨a, p⟩ := ih
    refine ⟨a + 1, ?_⟩
    rintro (_ | m) h rest
    · omega
    rw [suffixes, search, List.mem_append]
    first | exact .inl (p m (by omega) rest) | exact .inr (p m (by omega) rest)
  | seq _ _ l r =>
    obtain ⟨a, p⟩ := l
    obtain ⟨b, q⟩ := r
    refine ⟨max a b + 1, ?_⟩
    rintro (_ | m) h rest
    · omega
    rw [suffixes, search, List.mem_flatMap, List.append_assoc]
    exact ⟨_, p m (by omega) _, q m (by omega) rest⟩
  | rep _ small large _ ih => exact repeated small large ih

theorem derives_iff : Derives g e xs ↔ ∃ n, [] ∈ suffixes g n e xs := by
  constructor
  · intro h
    obtain ⟨a, p⟩ := complete h
    exact ⟨a, by simpa using p a (Nat.le_refl _) []⟩
  · rintro ⟨_, found⟩
    obtain ⟨w, rfl, p⟩ := sound found
    simpa using p

theorem witness (n : Nat) (found : [] ∈ suffixes g n e xs) : Derives g e xs :=
  derives_iff.mpr ⟨n, found⟩

/-- Every prefix is possible when a production is unknown. -/
def tails : Word → List Word
  | [] => [[]]
  | n :: ns => (n :: ns) :: tails ns

private theorem mem_tails (xs rest : Word) : rest ∈ tails (xs ++ rest) := by
  induction xs with
  | nil => cases rest <;> simp [tails]
  | cons _ _ ih => simp [tails, ih]

/-- Overestimate by allowing every prefix beyond the depth bound. -/
abbrev possible := search tails

/-- Even a partial exploration retains every genuinely derivable prefix. -/
theorem over (p : Derives g e xs) (n : Nat) (rest : Word) :
    rest ∈ possible g n e (xs ++ rest) := by
  induction n generalizing e xs rest with
  | zero => exact mem_tails xs rest
  | succ n ih =>
    cases p with
    | empty => simp [possible, search]
    | range l r => simp [possible, search, l, r]
    | ref found p =>
      rw [possible, search, found]
      exact ih p rest
    | left p => exact List.mem_append_left _ (ih p rest)
    | right p => exact List.mem_append_right _ (ih p rest)
    | seq p q =>
      rw [List.append_assoc]
      exact List.mem_flatMap.mpr ⟨_, ih p _, ih q _⟩
    | @rep lo hi body parts small large each =>
      cases parts with
      | nil =>
        have : lo = 0 := by simpa using small
        simp [possible, search, this]
      | cons x parts =>
        obtain ⟨nonzero, lower, upper⟩ := after_one (count := parts.length) small large
        have tail : Derives g (.rep (lo-1) (hi.map Nat.pred) body) parts.flatten :=
          .rep parts lower upper (fun y h => each y (List.mem_cons_of_mem _ h))
        rw [possible, search, ite_eq_right nonzero, List.flatten_cons, List.append_assoc]
        exact List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨_, ih (each x List.mem_cons_self) _, ih tail _⟩)

theorem reject (n : Nat) (absent : [] ∉ possible g n e xs) : ¬Derives g e xs :=
  fun p => absent (by simpa using over p n [])

/-- Try a concrete membership or nonmembership proof. The default depth
is for small examples. Inconclusive search leaves the goal unproved. -/
macro "prove_abnf" n:num : tactic => `(tactic|
  first
  | (apply Abnf.witness $n; decide +kernel)
  | (apply Abnf.reject $n; decide +kernel)
  | fail "ABNF search inconclusive. Check the claim or try a larger depth.")
macro "prove_abnf" : tactic => `(tactic| prove_abnf 16)

end Abnf
