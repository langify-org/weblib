/-!
# A grammar for source notation

A form relates a span of characters to its interpretation. Choice is union,
juxtaposition is concatenation, and a list consists of nonempty spans. The
only recursion is between matched delimiters. This is a restriction on the
*metagrammar*, never on the grammars described by the source.
-/
namespace Abnf.Source

abbrev Text := List Char
abbrev Language (α : Type) := Text → α → Prop

inductive Parts (p : Language α) : Language (List α) where
  | nil : Parts p [] []
  | cons : x ≠ [] → p x a → Parts p y as → Parts p (x ++ y) (a :: as)

inductive Form (ρ : Type) : Type → Type 1 where
  | atom (test : Char → Bool) : Form ρ Char
  | pure (a : α) : Form ρ α
  | map (p : Form ρ α) (f : α → β) : Form ρ β
  | pair (p : Form ρ α) (q : Form ρ β) : Form ρ (α × β)
  | alt (p q : Form ρ α) : Form ρ α
  | many (p : Form ρ α) : Form ρ (List α)
  | inside (left right : Char) : Form ρ ρ

namespace Form

def denotes (inner : Language ρ) : Form ρ α → Language α
  | .atom test => fun s c => s = [c] ∧ test c
  | .pure a => fun s b => s = [] ∧ a = b
  | .map p f => fun s b => ∃ a, denotes inner p s a ∧ f a = b
  | .pair p q => fun s v =>
      ∃ x y, s = x ++ y ∧ denotes inner p x v.1 ∧ denotes inner q y v.2
  | .alt p q => fun s a => denotes inner p s a ∨ denotes inner q s a
  | .many p => Parts (denotes inner p)
  | .inside l r => fun s a => ∃ x, s = l :: (x ++ [r]) ∧ inner x a

/-- Any finite nesting of the inner production is admissible. -/
def level (body : Form ρ ρ) : Nat → Language ρ
  | 0 => fun _ _ => False
  | n+1 => body.denotes (level body n)

def Generates (body : Form ρ ρ) (p : Form ρ α) (s : Text) (a : α) : Prop :=
  ∃ n, p.denotes (level body n) s a

private theorem transport {u v : Language ρ} {p : Form ρ α}
    (h : p.denotes u s a)
    (step : ∀ t b, t.length < s.length → u t b → v t b) : p.denotes v s a := by
  induction p generalizing s with
  | atom | pure => exact h
  | map p f ih =>
    obtain ⟨x, hx, rfl⟩ := h
    exact ⟨x, ih hx step, rfl⟩
  | pair p q left right =>
    obtain ⟨x, y, rfl, hp, hq⟩ := h
    simp only [List.length_append] at step
    exact ⟨_, _, rfl, left hp (fun t b lt => step t b (by omega)),
      right hq (fun t b lt => step t b (by omega))⟩
  | alt p q left right =>
    exact Or.imp (fun hp => left hp step) (fun hq => right hq step) h
  | many p ih =>
    change Parts _ _ _ at h ⊢
    induction h with
    | nil => exact .nil
    | cons ne hp _ tail =>
      simp only [List.length_append] at step
      exact .cons ne (ih hp (fun t b lt => step t b (by omega)))
        (tail (fun t b lt => step t b (by omega)))
  | inside l r =>
    obtain ⟨x, rfl, hx⟩ := h
    exact ⟨_, rfl, step _ _ (by simp; omega) hx⟩

/-- Each call is surrounded by delimiters, so proof search can use the
source length without imposing a dialect-specific nesting limit. -/
theorem generates_iff {body : Form ρ ρ} {p : Form ρ α} :
    Generates body p s a ↔ p.denotes (level body s.length) s a := by
  suffices ∀ k, ∀ {n α} {q : Form ρ α} {x b}, q.denotes (level body n) x b →
      x.length ≤ k → q.denotes (level body k) x b from
    ⟨fun ⟨_, h⟩ => this _ h (Nat.le_refl _), fun h => ⟨_, h⟩⟩
  intro k
  induction k with
  | zero =>
    intro n α q x b h le
    exact transport h (by intros; omega)
  | succ k ih =>
    intro n α q x b h le
    apply transport h
    intro t y smaller ht
    cases n with
    | zero => exact False.elim ht
    | succ n => exact ih (n := n) (q := body) ht (by omega)

end Form
end Abnf.Source
