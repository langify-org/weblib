import Http.Quoted

/-!
# Nested comments
RFC 9110 §§5.6.4–5.6.5. Expose the nesting and the original quoted
pairs as a balanced sequence of events. Comments consume bytes only at
an explicit comment position in an enclosing production.
-/

namespace Http.Comment
open Matches

inductive Event where
  | enter | leave
  | text (f : Fragment)
  deriving Repr, DecidableEq

def Event.spell : Event → Octets
  | .enter => [40]
  | .leave => [41]
  | .text f => f.spell

/-- Each nesting constructor introduces both delimiters. An escaped
parenthesis instead introduces one text event. No depth bound. -/
inductive Body : Octets → List Event → Prop where
  | nil : Body [] []
  | text : f.Valid ctext → Body y ys → Body (f.spell ++ y) (.text f :: ys)
  | nest : Body x xs → Body y ys →
      Body (40 :: (x ++ 41 :: y)) (.enter :: (xs ++ .leave :: ys))

/-- Events describe the interior of one comment. -/
def Reads (s : Octets) (events : List Event) : Prop :=
  ∃ body, s = 40 :: (body ++ [41]) ∧ Body body events

/-- The sender SHOULD escape only parentheses and backslashes here. -/
def Preferred (events : List Event) : Prop :=
  ∀ f, Event.text f ∈ events → f.Preferred ctext

theorem Body.lossless (h : Body x xs) : xs.flatMap Event.spell = x := by
  induction h <;> simp_all [Event.spell]

theorem Reads.lossless (h : Reads s events) :
    40 :: (events.flatMap Event.spell ++ [41]) = s := by
  obtain ⟨x, rfl, hx⟩ := h
  rw [hx.lossless]

theorem Body.append (p : Body s es) (q : Body t fs) : Body (s ++ t) (es ++ fs) := by
  induction p with
  | nil => exact q
  | text ok _ ih => simpa using Body.text ok ih
  | nest first _ _ ih => simpa using Body.nest first ih

/-- A closing parenthesis closes the innermost unclosed comment.
Escaped delimiters count as one text event. -/
theorem Body.split (p : Body s es) (q : Body t fs)
    (eq : s ++ 41 :: a = t ++ 41 :: b) : es = fs ∧ a = b := by
  have op {f : Fragment} (ok : f.Valid ctext) {x y} : f.spell ++ x ≠ 40 :: y :=
    ok.not_delimiter (by decide) (by decide)
  have cl {f : Fragment} (ok : f.Valid ctext) {x y} : f.spell ++ x ≠ 41 :: y :=
    ok.not_delimiter (by decide) (by decide)
  induction p generalizing t fs a b with
  | nil =>
    cases q with
    | nil => simpa using eq
    | text ok => exact (cl ok (by simpa using eq.symm)).elim
    | nest => simp at eq
  | text left _ ih =>
    cases q with
    | nil => exact (cl left (by simpa using eq)).elim
    | text right tail =>
      simp only [List.append_assoc] at eq
      obtain ⟨rfl, rem⟩ := left.split right (by decide) eq
      obtain ⟨rfl, rfl⟩ := ih tail rem
      exact ⟨rfl, rfl⟩
    | nest => exact (op left (by simpa using eq)).elim
  | nest _ _ inner next =>
    cases q with
    | nil => simp at eq
    | text right => exact (op right (by simpa using eq.symm)).elim
    | nest first tail =>
      simp only [List.append_assoc, List.cons_append, List.cons.injEq, true_and] at eq
      obtain ⟨rfl, rem⟩ := inner first eq
      obtain ⟨rfl, rfl⟩ := next tail rem
      exact ⟨rfl, rfl⟩

theorem Reads.prefix_free (l : Reads s es) (r : Reads t fs) (eq : s ++ a = t ++ b) :
    es = fs ∧ a = b := by
  obtain ⟨_, rfl, x⟩ := l
  obtain ⟨_, rfl, y⟩ := r
  exact x.split y (by simpa using eq)

theorem Reads.unique (a : Reads s es) (b : Reads s fs) : es = fs :=
  (a.prefix_free b (a := []) (b := []) rfl).1

private theorem delimiters :
    Matches (.ref "comment") s ↔ ∃ x, s = 40 :: (x ++ [41]) ∧
      Matches (.rep 0 none (.ref "comment-unit")) x := by
  have l (w) : Matches (.range 40 40) w ↔ w = [40] := literal 40
  have r (w) : Matches (.range 41 41) w ↔ w = [41] := literal 41
  rw [rule "comment" (.seq (.range 40 40)
      (.seq (.rep 0 none (.ref "comment-unit")) (.range 41 41)))]
  simp only [seq_iff, l, r]
  constructor
  · rintro ⟨_, _, rfl, ⟨x, _, h, rfl, rfl⟩, rfl⟩
    exact ⟨x, rfl, h⟩
  · rintro ⟨x, rfl, h⟩
    exact ⟨_, _, rfl, ⟨_, _, h, rfl, rfl⟩, rfl⟩

private theorem unit_iff :
    Matches (.ref "comment-unit") x ↔
      (∃ f : Fragment, f.Valid ctext ∧ x = f.spell) ∨ Matches (.ref "comment") x := by
  rw [rule "comment-unit" (.alt (.alt (.ref "ctext") (.ref "quoted-pair")) (.ref "comment")),
    alt_iff, Fragment.matches_iff ctext_symbol]

private theorem body_sound (h : Body s xs) : Matches (.rep 0 none (.ref "comment-unit")) s := by
  have prepend {x y} (hx : Matches (.ref "comment-unit") x)
      (hy : Matches (.rep 0 none (.ref "comment-unit")) y) :
      Matches (.rep 0 none (.ref "comment-unit")) (x ++ y) := by
    obtain ⟨parts, ok, rfl⟩ := star_iff.mp hy
    exact star_iff.mpr ⟨x :: parts, List.forall_mem_cons.mpr ⟨hx, ok⟩, rfl⟩
  induction h with
  | nil => exact star_iff.mpr ⟨[], by simp⟩
  | text ok _ ih => exact prepend (unit_iff.mpr (.inl ⟨_, ok, rfl⟩)) ih
  | nest _ _ left right =>
    simpa using prepend (unit_iff.mpr (.inr (delimiters.mpr ⟨_, rfl, left⟩))) right

private theorem body_complete (s : Octets) (h : Matches (.rep 0 none (.ref "comment-unit")) s) :
    ∃ xs, Body s xs := by
  obtain ⟨parts, ok, eq⟩ := star_iff.mp h
  cases parts with
  | nil => exact ⟨[], by rw [eq]; exact .nil⟩
  | cons x rest =>
    obtain ⟨one, tail⟩ := List.forall_mem_cons.mp ok
    have t : Matches (.rep 0 none (.ref "comment-unit")) rest.flatten :=
      star_iff.mpr ⟨rest, tail, rfl⟩
    rw [List.flatten_cons] at eq
    rcases unit_iff.mp one with ⟨f, good, rfl⟩ | nested
    · have pos : 0 < f.spell.length := by cases f <;> simp [Fragment.spell]
      obtain ⟨ys, hy⟩ := body_complete rest.flatten t
      rw [eq]
      exact ⟨_, .text good hy⟩
    · obtain ⟨inner, rfl, innerOk⟩ := delimiters.mp nested
      obtain ⟨xs, hx⟩ := body_complete inner innerOk
      obtain ⟨ys, hy⟩ := body_complete rest.flatten t
      rw [eq]
      exact ⟨_, by simpa using Body.nest hx hy⟩
termination_by s.length
decreasing_by all_goals simp [eq]; omega

theorem syntax_iff : Syntax "comment" s ↔ ∃ events, Reads s events := by
  change Matches (.ref "comment") s ↔ _
  rw [delimiters]
  constructor
  · rintro ⟨inner, rfl, h⟩
    obtain ⟨xs, ok⟩ := body_complete _ h
    exact ⟨xs, inner, rfl, ok⟩
  · rintro ⟨_, inner, rfl, h⟩
    exact ⟨inner, rfl, body_sound h⟩

end Http.Comment
