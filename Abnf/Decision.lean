import Abnf.Witness

/-! Total membership when the reachable references can be fully expanded.

The expansion budget is used once for the grammar. It never limits the word.
The resulting function gives sufficient search depth for each input length. -/
namespace Abnf

abbrev Bound := Nat → Nat

def bound (g : Grammar) : Nat → Expr → Option Bound
  | 0, _ => none
  | _+1, .empty | _+1, .range .. => some (fun _ => 1)
  | n+1, .ref key => do
    let body ← g.lookup key
    let f ← bound g n body
    return fun size => f size + 1
  | n+1, .alt a b | n+1, .seq a b => do
    let f ← bound g n a
    let h ← bound g n b
    return fun size => max (f size) (h size) + 1
  | n+1, .rep lo _ e => do
    let f ← bound g n e
    return fun size => f size + size + lo + 1

private def Within (g : Grammar) (e : Expr) (size depth : Nat) : Prop :=
  ∀ {xs}, Derives g e xs → xs.length ≤ size → ∀ k ≥ depth, ∀ rest,
    rest ∈ suffixes g k e (xs ++ rest)

/-- Empty occurrences can be dropped once the lower bound is satisfied.
All remaining occurrences either consume a terminal or decrease that bound. -/
private theorem repeat_bound {parts : List Word} (body : Within g e size depth)
    (small : lo ≤ parts.length) (large : ∀ n, hi = some n → parts.length ≤ n)
    (each : ∀ w ∈ parts, Derives g e w) (len : parts.flatten.length ≤ size)
    (fuel : depth + parts.flatten.length + lo + 1 ≤ k) (rest : Word) :
    rest ∈ suffixes g k (.rep lo hi e) (parts.flatten ++ rest) := by
  induction parts generalizing k lo hi with
  | nil =>
    have : lo = 0 := by simpa using small
    subst lo
    cases k with
    | zero => omega
    | succ k => simp [suffixes, search]
  | cons x parts ih =>
    have sub := fun y h => each y (List.mem_cons_of_mem x h)
    simp only [List.flatten_cons, List.length_append] at len fuel
    by_cases skip : x = [] ∧ lo = 0
    · obtain ⟨rfl, rfl⟩ := skip
      apply ih (Nat.zero_le _) _ sub (by simpa using len) (by simpa using fuel)
      intro n h
      exact Nat.le_of_succ_le (large _ h)
    obtain ⟨nz, lower, upper⟩ := after_one (count := parts.length) small large
    cases k with
    | zero => omega
    | succ k =>
      have progress : 0 < x.length ∨ 0 < lo := by
        rw [List.length_pos_iff]; by_cases h : x = []
        · exact .inr (Nat.pos_of_ne_zero (fun z => skip ⟨h, z⟩))
        · exact .inl h
      rw [suffixes, search, ite_eq_right nz, List.flatten_cons, List.append_assoc]
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨_, body (each x List.mem_cons_self) (by omega) k (by omega) _,
          ih lower upper sub (by omega) (by omega)⟩)

private theorem enough (cert : bound g n e = some f) (size : Nat) :
    Within g e size (f size) := by
  induction n generalizing e f with
  | zero => contradiction
  | succ n ih =>
    cases e <;> simp only [bound, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at cert
    case empty | range =>
      cases cert
      intro xs h _ k fuel rest
      cases k with
      | zero => contradiction
      | succ k =>
        cases h
        simp [suffixes, search, *]
    case ref =>
      obtain ⟨_, resolved, _, good, eq⟩ := cert
      cases eq
      intro xs h len k fuel rest
      cases k with
      | zero => contradiction
      | succ k =>
        rw [suffixes, search, resolved]
        exact ih good ((Derives.ref_iff resolved).mp h) len _ (Nat.le_of_succ_le_succ fuel) _
    case alt =>
      obtain ⟨_, l, _, r, eq⟩ := cert
      cases eq
      intro xs h len k fuel rest
      cases k with
      | zero => contradiction
      | succ k =>
        have ⟨a,b⟩ := Nat.max_le.mp (Nat.le_of_succ_le_succ fuel)
        rw [suffixes, search, List.mem_append]
        exact (Derives.alt_iff.mp h).imp (fun p => ih l p len k a rest) (fun p => ih r p len k b rest)
    case seq =>
      obtain ⟨_, l, _, r, eq⟩ := cert
      cases eq
      intro xs h len k fuel rest
      obtain ⟨u,v,p,q,rfl⟩ := Derives.seq_iff.mp h
      rw [List.length_append] at len
      cases k with
      | zero => contradiction
      | succ k =>
        have ⟨a,b⟩ := Nat.max_le.mp (Nat.le_of_succ_le_succ fuel)
        rw [suffixes, search, List.mem_flatMap, List.append_assoc]
        exact ⟨_, ih l p (by omega) k a _, ih r q (by omega) k b _⟩
    case rep =>
      obtain ⟨_, good, eq⟩ := cert
      cases eq
      intro xs h len k fuel rest
      obtain ⟨parts, small, large, each, rfl⟩ := Derives.rep_iff.mp h
      dsimp at fuel
      exact repeat_bound (ih good) small large each len (by omega) _

/-- Evidence that the budget suffices to expand a rule, independent of the input. -/
def Covered (g : Grammar) (name : String) (n : Nat) : Prop :=
  (bound g n (.ref (canonical name))).isSome

instance : Decidable (Covered g name n) :=
  inferInstanceAs (Decidable ((bound g n (.ref (canonical name))).isSome = true))

/-- Build a Boolean membership test only after the grammar check has succeeded. -/
def check (g : Grammar) (name : String) (n : Nat) (ok : Covered g name n) : Word → Bool :=
  let e := Expr.ref (canonical name)
  let f := (bound g n e).get ok
  fun xs => (suffixes g (f xs.length) e xs).contains []

theorem check_iff {ok : Covered g name n} :
    check g name n ok xs = true ↔ Accepts g name xs := by
  rw [check, List.contains_iff_mem]
  constructor
  · exact witness _
  · intro p
    simpa using enough (Option.some_get ok).symm xs.length p (Nat.le_refl _) _ (Nat.le_refl _) []

end Abnf
