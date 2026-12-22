import Http.Comment

/-!
# Positions in field definitions
RFC 9110 §§5.6.3–5.6.5. An extension can compose a field definition
from the common productions. A position selects an explicit reference
in that expression and derives everything on either side of it. Named
components are atomic at this level, so the OWS in the *definition*
of BWS cannot accidentally authorize inserting a space at a BWS site.
-/

namespace Http
open Abnf

/-- One occurrence of a common rule in a field expression. Give the
enclosing expression with field-specific abbreviations expanded. As
in `Abnf.Derives`, references have canonical rule names. -/
inductive Position (name : String) : Expr → Octets → Octets → Prop where
  | here : Position name (.ref name) [] []
  | left : Position name e l r → Position name (.alt e f) l r
  | right : Position name f l r → Position name (.alt e f) l r
  | before : Position name e l r → Matches f y → Position name (.seq e f) l (r ++ y)
  | after : Matches e x → Position name f l r → Position name (.seq e f) (x ++ l) r
  | repeatAt {xs ys : List Octets} :
      lo ≤ xs.length + 1 + ys.length →
      (∀ n, hi = some n → xs.length + 1 + ys.length ≤ n) →
      (∀ x ∈ xs ++ ys, Matches e x) → Position name e l r →
      Position name (.rep lo hi e) (xs.flatten ++ l) (r ++ ys.flatten)

/-- Substitute a complete production without disturbing other choices,
boundaries or repetition counts in the surrounding derivation. -/
theorem Position.fill (pos : Position name e l r) (h : Matches (.ref name) x) :
    Matches e (l ++ x ++ r) := by
  induction pos with
  | here => simpa
  | left _ ih => exact Matches.alt_iff.mpr (.inl ih)
  | right _ ih => exact Matches.alt_iff.mpr (.inr ih)
  | before _ after ih => exact Matches.seq_iff.mpr ⟨_, _, ih, after, by simp⟩
  | after before _ ih => exact Matches.seq_iff.mpr ⟨_, _, before, ih, by simp⟩
  | @repeatAt lo hi e l r xs ys lower upper rest _ ih =>
    refine Matches.rep_iff.mpr ⟨xs ++ (l ++ x ++ r) :: ys, ?_, ?_, ?_, by simp⟩
    · simp; omega
    · intro n heq
      have := upper n heq
      simp
      omega
    · intro w hw
      simp only [List.mem_append, List.mem_cons] at hw
      rcases hw with inl | rfl | inr
      · exact rest _ (List.mem_append_left _ inl)
      · exact ih
      · exact rest _ (List.mem_append_right _ inr)

theorem Position.reference (p : Position name (.ref ref) l r) : ref = name := by
  cases p
  rfl

/-- §5.6.5. Parentheses are parsed as a comment only at a comment
position. The bytes of the entire field remain available. -/
def Comment.At (e : Expr) (s : Octets) (events : List Event) : Prop :=
  ∃ l x r, Position "comment" e l r ∧ Reads x events ∧ s = l ++ x ++ r

theorem Comment.At.matches (h : At e s events) : Matches e s := by
  obtain ⟨_, _, _, pos, read, rfl⟩ := h
  exact pos.fill (syntax_iff.mpr ⟨_, read⟩)

/-- Even a balanced substring `(x)` is data inside a quoted string. -/
theorem Comment.not_in_quoted : ¬ At (.ref "quoted-string") s events := by
  rintro ⟨_, _, _, pos, _⟩
  exact (by decide : "quoted-string" ≠ "comment") pos.reference

def Space.rule : Space → String
  | .optional => "ows"
  | .required => "rws"
  | .bad => "bws"

theorem Space.matches {k : Space} : Matches (.ref k.rule) x ↔ k.Reads x := by
  cases k
  · exact ows_iff
  · exact rws_iff
  · exact bws_iff

/-- §5.6.3 permits this replacement at a known site. A run of white
space in quoted data supplies no such position. -/
theorem Space.Interprets.substitute {k : Space} (h : k.Interprets x y)
    (pos : Position k.rule e l r) :
    Matches e (l ++ x ++ r) ∧ Matches e (l ++ y ++ r) :=
  ⟨pos.fill (Space.matches.mpr h.1), pos.fill (Space.matches.mpr h.canonical.1)⟩

end Http
