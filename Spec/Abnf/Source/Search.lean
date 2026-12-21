import Abnf.Source.Form

/-!
# Deciding the source language

Keep the suffix with each interpretation. In particular, a space can
introduce another factor or precede a slash. Discarding an alternative
before checking the next production would lose completeness.
-/
namespace Abnf.Source.Form

abbrev Scan (α : Type) := Text → List (α × Text)

private def Exact (run : Scan α) (p : Language α) : Prop :=
  ∀ {s a t}, (a,t) ∈ run s ↔ ∃ x, s = x ++ t ∧ p x a

private def series (run : Scan α) : Nat → Scan (List α)
  | 0, s => [([],s)]
  | n+1, s => ([],s) :: (run s).flatMap fun (a,t) =>
      if t.length < s.length then
        (series run n t).map fun (as,u) => (a::as,u)
      else []

private theorem series_exact (h : Exact run p) : Exact (fun s => series run s.length s) (Parts p) := by
  suffices ∀ n s a t, s.length ≤ n →
      ((a,t) ∈ series run n s ↔ ∃ x, s = x ++ t ∧ Parts p x a) from
    fun {s a t} => this _ s a t (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro s a t small
    constructor
    · intro mem
      cases List.mem_singleton.mp mem
      exact ⟨[], rfl, .nil⟩
    · rintro ⟨_, rfl, done⟩
      cases done with
      | nil => exact List.mem_singleton_self _
      | cons ne =>
        simp only [List.length_append] at small
        exact absurd (List.length_eq_zero_iff.mp (by omega)) ne
  | succ n ih =>
    intro s a t small
    rw [series, List.mem_cons, List.mem_flatMap]
    constructor
    · rintro (eq | ⟨⟨b,u⟩, first, rest⟩)
      · cases eq; exact ⟨[], rfl, .nil⟩
      · dsimp only at rest
        split at rest
        · obtain ⟨⟨bs,v⟩, more, eq⟩ := List.mem_map.mp rest
          cases eq
          obtain ⟨x, rfl, hb⟩ := h.mp first
          obtain ⟨y, rfl, hy⟩ := (ih _ _ _ (by omega)).mp more
          refine ⟨x ++ y, (List.append_assoc ..).symm, .cons ?_ hb hy⟩
          rintro rfl
          simp at *
        · contradiction
    · rintro ⟨_, rfl, done⟩
      cases done with
      | nil => exact .inl rfl
      | @cons x b y bs ne hb hy =>
        rw [List.append_assoc]
        refine .inr ⟨(b, y ++ t), h.mpr ⟨_, rfl, hb⟩, ?_⟩
        have pos := List.length_pos_iff.mpr ne
        simp only [List.length_append] at small ⊢
        rw [ite_eq_left (by omega)]
        exact List.mem_map.mpr ⟨(bs, t),
          (ih _ _ _ (by simp only [List.length_append]; omega)).mpr ⟨_, rfl, hy⟩, rfl⟩

private def close (r : Char) : α × Text → Option (α × Text)
  | (a, c::t) => if c == r then some (a,t) else none
  | _ => none

private theorem close_iff : close r u = some (a,t) ↔ u = (a,r::t) := by
  rcases u with ⟨b,_|⟨c,cs⟩⟩
  · simp [close]
  · by_cases h : c = r <;> simp [close, h]

def scan (inner : Scan ρ) : Form ρ α → Scan α
  | .atom test, c::s => if test c then [(c,s)] else []
  | .atom _, [] => []
  | .pure a, s => [(a,s)]
  | .map p f, s => (scan inner p s).map fun (a,t) => (f a,t)
  | .pair p q, s => (scan inner p s).flatMap fun (a,t) =>
      (scan inner q t).map fun (b,u) => ((a,b),u)
  | .alt p q, s => scan inner p s ++ scan inner q s
  | .many p, s => series (scan inner p) s.length s
  | .inside l r, c::s => if c == l then (inner s).filterMap (close r) else []
  | .inside .., [] => []

private theorem scan_exact {inner : Scan ρ} {lang : Language ρ} (h : Exact inner lang) (p : Form ρ α) :
    Exact (scan inner p) (p.denotes lang) := by
  induction p with
  | atom test =>
    rintro (_ | ⟨c,s⟩) a t
    · simp [scan, denotes]
    · by_cases hc : test c <;> simp [scan, denotes, hc] <;> grind
  | pure a =>
    intro s b t
    simp [scan, denotes, eq_comm, and_comm]
  | map p f ih =>
    intro s b t
    simp only [scan, List.mem_map, Prod.exists, Prod.mk.injEq, denotes]
    constructor
    · rintro ⟨a, _, mem, rfl, rfl⟩
      obtain ⟨x, eq, hx⟩ := ih.mp mem
      exact ⟨_, eq, _, hx, rfl⟩
    · rintro ⟨x, eq, a, ha, rfl⟩
      exact ⟨a, t, ih.mpr ⟨_, eq, ha⟩, rfl, rfl⟩
  | pair p q l r =>
    rintro s ⟨a,b⟩ t
    simp only [scan, List.mem_flatMap, List.mem_map, Prod.exists, Prod.mk.injEq, denotes]
    constructor
    · rintro ⟨_, u, hu, _, _, hv, ⟨rfl,rfl⟩, rfl⟩
      obtain ⟨x, rfl, hx⟩ := l.mp hu
      obtain ⟨y, rfl, hy⟩ := r.mp hv
      exact ⟨_, (List.append_assoc ..).symm, _, _, rfl, hx, hy⟩
    · rintro ⟨_, rfl, x, y, rfl, hx, hy⟩
      rw [List.append_assoc]
      exact ⟨_, _, l.mpr ⟨_, rfl, hx⟩, _, _, r.mpr ⟨_, rfl, hy⟩, ⟨rfl,rfl⟩, rfl⟩
  | alt p q l r =>
    intro s a t
    rw [scan, List.mem_append, l, r, denotes]
    simp only [and_or_left, exists_or]
  | many p ih => exact series_exact ih
  | inside l r =>
    rintro (_ | ⟨c,s⟩) a t
    · simp [scan, denotes]
    · by_cases eq : c = l
      · subst c
        simp [scan, denotes, List.mem_filterMap, close_iff]
        rw [h]
        constructor
        · rintro ⟨x, rfl, hx⟩
          exact ⟨l :: (x ++ [r]), by simp, x, rfl, hx⟩
        · rintro ⟨_, eq, x, rfl, hx⟩
          exact ⟨x, by simpa using eq, hx⟩
      · simp [scan, denotes, eq]
        rintro _ h _ rfl
        simp [eq] at h

private def descend (body : Form ρ ρ) : Nat → Scan ρ
  | 0 => fun _ => []
  | n+1 => scan (descend body n) body

private theorem descend_exact (body : Form ρ ρ) (n : Nat) :
    Exact (descend body n) (level body n) := by
  induction n with
  | zero => intro s a t; simp [descend, level]
  | succ n ih => exact scan_exact ih body

/-- All interpretations consuming the whole source. -/
def readings (body : Form ρ ρ) (p : Form ρ α) (s : Text) : List α :=
  (scan (descend body s.length) p s).filterMap fun (a,t) =>
    if t.isEmpty then some a else none

theorem mem_readings : a ∈ readings body p s ↔ Generates body p s a := by
  simp [readings, List.mem_filterMap, generates_iff, scan_exact (descend_exact body s.length) p]
  constructor
  · rintro ⟨_, _, ⟨x, eq, hx⟩, rfl, rfl⟩
    simp at eq
    exact eq.symm ▸ hx
  · intro h
    exact ⟨_, [], ⟨s, by simp, h⟩, rfl, rfl⟩

end Abnf.Source.Form
