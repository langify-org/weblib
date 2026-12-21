import Abnf

/-! Optional proof search for concrete examples. The bound limits recursion
along a branch. Only a successful search at a finite bound is evidence. -/
namespace Abnf

abbrev Word := List Nat

/-- Suffixes left after deriving a prefix. Keeping every result avoids
committing to the first matching alternative. -/
def suffixes (g : Grammar) : Nat → Expr → Word → List Word
  | 0, _, _ => []
  | _+1, .empty, xs => [xs]
  | _+1, .range lo hi, n :: ns => if lo ≤ n ∧ n ≤ hi then [ns] else []
  | _+1, .range .., [] => []
  | k+1, .ref key, xs =>
    match g.lookup key with
    | some e => suffixes g k e xs
    | none => []
  | k+1, .alt a b, xs => suffixes g k a xs ++ suffixes g k b xs
  | k+1, .seq a b, xs => (suffixes g k a xs).flatMap (suffixes g k b)
  | k+1, .rep lo hi e, xs =>
    (if lo = 0 then [xs] else []) ++
    (if hi = some 0 then [] else
      (suffixes g k e xs).flatMap (suffixes g k (.rep (lo-1) (hi.map Nat.pred) e)))

theorem sound (found : rest ∈ suffixes g n e input) :
    ∃ xs, input = xs ++ rest ∧ Derives g e xs := by
  induction n generalizing e input rest with
  | zero => simp [suffixes] at found
  | succ k ih =>
    cases e with
    | empty =>
      simp [suffixes] at found
      subst rest
      exact ⟨_, rfl, .empty⟩
    | range lo hi =>
      cases input with
      | nil => simp [suffixes] at found
      | cons x xs =>
        rw [suffixes] at found
        split at found
        · rename_i ok
          obtain rfl := List.mem_singleton.mp found
          exact ⟨_, rfl, .range ok.1 ok.2⟩
        · contradiction
    | ref =>
      rw [suffixes] at found
      split at found
      · rename_i eq
        obtain ⟨_, h, p⟩ := ih found
        exact ⟨_, h, .ref eq p⟩
      · contradiction
    | alt a b =>
      rw [suffixes, List.mem_append] at found
      rcases found with l | r
      · obtain ⟨_, h, p⟩ := ih l
        exact ⟨_, h, .left p⟩
      · obtain ⟨_, h, p⟩ := ih r
        exact ⟨_, h, .right p⟩
    | seq a b =>
      rw [suffixes, List.mem_flatMap] at found
      obtain ⟨_, l, r⟩ := found
      obtain ⟨xs, rfl, p⟩ := ih l
      obtain ⟨ys, rfl, q⟩ := ih r
      exact ⟨_, (List.append_assoc ..).symm, .seq p q⟩
    | rep lo hi body =>
      rw [suffixes, List.mem_append] at found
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
    · simp [suffixes]
  | cons x parts ih =>
    have nonzero : hi ≠ some 0 := by
      rintro rfl
      have := large 0 rfl
      simp at this
    have upper : ∀ n, hi.map Nat.pred = some n → parts.length ≤ n := by
      intro n hn
      obtain ⟨k, h, rfl⟩ := Option.map_eq_some_iff.mp hn
      have := large k h
      simp at this
      rw [Nat.pred_eq_sub_one]
      omega
    obtain ⟨a, p⟩ := each x List.mem_cons_self
    obtain ⟨b, q⟩ := ih (lo := lo-1) (by simp at small; omega) upper
      (fun y h => each y (List.mem_cons_of_mem _ h))
    refine ⟨max a b + 1, ?_⟩
    rintro (_ | m) h rest
    · omega
    rw [suffixes, ite_eq_right nonzero, List.mem_append, List.flatten_cons, List.append_assoc]
    exact .inr (List.mem_flatMap.mpr ⟨_, p m (by omega) _, q m (by omega) rest⟩)

private theorem complete (h : Derives g e xs) : Eventually g e xs := by
  induction h with
  | empty =>
    refine ⟨1, ?_⟩
    rintro (_ | m) h rest
    · contradiction
    · simp [suffixes]
  | range p q =>
    refine ⟨1, ?_⟩
    rintro (_ | m) h rest
    · contradiction
    · simp [suffixes, p, q]
  | ref found _ ih =>
    obtain ⟨a, p⟩ := ih
    refine ⟨a + 1, ?_⟩
    rintro (_ | m) h rest
    · omega
    rw [suffixes, found]
    exact p m (by omega) rest
  | left _ ih | right _ ih =>
    obtain ⟨a, p⟩ := ih
    refine ⟨a + 1, ?_⟩
    rintro (_ | m) h rest
    · omega
    rw [suffixes, List.mem_append]
    first | exact .inl (p m (by omega) rest) | exact .inr (p m (by omega) rest)
  | seq _ _ l r =>
    obtain ⟨a, p⟩ := l
    obtain ⟨b, q⟩ := r
    refine ⟨max a b + 1, ?_⟩
    rintro (_ | m) h rest
    · omega
    rw [suffixes, List.mem_flatMap, List.append_assoc]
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

end Abnf
