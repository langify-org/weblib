import Abnf.Codec.Basic

namespace Abnf.Codec

abbrev Series (α : Type) (lo : Nat) (hi : Option Nat) :=
  {xs : List α // lo ≤ xs.length ∧ ∀ n, hi = some n → xs.length ≤ n}

namespace Series

private def cons (x : α) (xs : Series α (lo-1) (hi.map Nat.pred)) (nz : hi ≠ some 0) :
    Series α lo hi :=
  ⟨x :: xs.val, by
    have := xs.property.1
    simp only [List.length_cons]
    constructor
    · omega
    · rintro n rfl
      have bound := xs.property.2 n.pred rfl
      simp at nz
      rw [Nat.pred_eq_sub_one] at bound
      omega⟩

variable (c : Codec g e)

private def done (α : Type) (lo : Nat) (hi : Option Nat) (input : Word) :
    List (Series α lo hi × Word) :=
  if h : lo = 0 then [(⟨[], by simp [h]⟩, input)] else []

/-- Count even empty matches while the lower bound requires them.
Afterwards, omit redundant empty matches to guarantee progress. -/
private def scan : Nat → (lo : Nat) → (hi : Option Nat) → Word →
    List (Series c.Value lo hi × Word)
  | 0, lo, hi, w => done _ lo hi w
  | k+1, lo, hi, w =>
    done _ lo hi w ++
    if nz : hi ≠ some 0 then
      (c.scan w).flatMap fun (v, tail) =>
        if lo = 0 ∧ (c.render v).isEmpty then [] else
          (scan k (lo-1) (hi.map Nat.pred) tail).map fun (vs, rest) => (cons v vs nz, rest)
    else []

private theorem sound {vs : Series c.Value lo hi}
    (hit : (vs, rest) ∈ scan c k lo hi input) :
    vs.val.flatMap c.render ++ rest = input := by
  induction k generalizing lo hi vs input with
  | zero =>
    simp only [scan, done] at hit
    split at hit
    · cases List.mem_singleton.mp hit; rfl
    · contradiction
  | succ k ih =>
    rw [scan, List.mem_append] at hit
    rcases hit with hit | hit
    · unfold done at hit
      split at hit
      · cases List.mem_singleton.mp hit; rfl
      · contradiction
    split at hit
    · obtain ⟨⟨v, tail⟩, hx, more⟩ := List.mem_flatMap.mp hit
      dsimp only at more
      split at more
      · contradiction
      obtain ⟨⟨ys, _⟩, hy, eq⟩ := List.mem_map.mp more
      cases eq
      simp only [cons, List.flatMap_cons, List.append_assoc, ih hy, c.sound hx]
    · contradiction

private theorem complete {parts : List Word}
    (small : lo ≤ parts.length) (large : ∀ n, hi = some n → parts.length ≤ n)
    (each : ∀ w ∈ parts, Derives g e w) (fuel : parts.flatten.length + lo ≤ k) (rest : Word) :
    ∃ vs, (vs, rest) ∈ scan c k lo hi (parts.flatten ++ rest) := by
  induction parts generalizing lo hi k with
  | nil =>
    have : lo = 0 := by simpa using small
    subst lo
    cases k with
    | zero => simp [scan, done]
    | succ k => exact ⟨⟨[], by simp⟩, List.mem_append_left _ (by simp [done])⟩
  | cons x parts ih =>
    have sub := fun y h => each y (List.mem_cons_of_mem x h)
    simp only [List.flatten_cons, List.length_append] at fuel
    by_cases skip : lo = 0 ∧ x = []
    · obtain ⟨rfl, rfl⟩ := skip
      apply ih (Nat.zero_le _) _ sub (by simpa using fuel)
      intro n h
      exact Nat.le_of_succ_le (large _ h)
    obtain ⟨nz, lower, upper⟩ := after_one (count := parts.length) small large
    obtain ⟨v, hx⟩ := c.complete (each x List.mem_cons_self) (parts.flatten ++ rest)
    have word := List.append_cancel_right (c.sound hx)
    have next : ¬(lo = 0 ∧ (c.render v).isEmpty) := by simpa [word] using skip
    have progress : 0 < x.length ∨ 0 < lo := by
      rw [List.length_pos_iff]
      by_cases h : x = []
      · exact .inr (Nat.pos_of_ne_zero (fun z => skip ⟨z, h⟩))
      · exact .inl h
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨ys, hy⟩ := ih lower upper sub (k := k) (by omega)
      rw [scan, dite_eq_left nz, List.flatten_cons, List.append_assoc]
      refine ⟨cons v ys nz, List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hx, ?_⟩)⟩
      dsimp only
      rw [ite_eq_right next]
      exact List.mem_map.mpr ⟨_, hy, rfl⟩

end Series

def rep (lo : Nat) (hi : Option Nat) (c : Codec g e) : Codec g (.rep lo hi e) where
  Value := Series c.Value lo hi
  render vs := vs.val.flatMap c.render
  valid vs := by
    rw [List.flatMap_def]
    refine .rep _ (by simpa using vs.property.1) (by simpa using vs.property.2) ?_
    intro w h
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
    exact c.valid v
  scan w := Series.scan c (w.length + lo) lo hi w
  sound := Series.sound c
  complete := by
    intro w h rest
    obtain ⟨parts, small, large, each, rfl⟩ := Derives.rep_iff.mp h
    exact Series.complete c small large each (by simp) rest

/-- Keep general bounds as a subtype, and expose the three familiar
special cases using the corresponding Lean data structures. -/
def repetition (lo : Nat) (hi : Option Nat) (c : Codec g e) : Codec g (.rep lo hi e) :=
  match lo, hi with
  | 0, none => (rep 0 none c).recode (α := List c.Value) (·.val)
      (fun xs => ⟨xs, by simp⟩) (fun _ => rfl)
  | 0, some 1 => (rep 0 (some 1) c).recode (α := Option c.Value) (·.val.head?)
      (fun x => ⟨x.toList, by cases x <;> simp⟩) (by
        rintro ⟨xs, _, bound⟩
        have h := bound 1 rfl
        apply Subtype.ext
        match xs with
        | [] | [_] => rfl
        | _ :: _ :: _ => simp at h)
  | n, some m =>
    if same : n = m then
      (rep n (some m) c).recode (α := Vector c.Value n)
        (fun xs => ⟨xs.val.toArray, by
          have lower := xs.property.1
          have upper := xs.property.2 m rfl
          rw [List.size_toArray]; omega⟩)
        (fun v => ⟨v.toList, by simp [same]⟩)
        (by intro xs; apply Subtype.ext; simp)
    else rep n (some m) c
  | n, none => rep n none c

end Abnf.Codec
