import Http.Lists

/-!
# Expanding the # notation
RFC 9110 §§5.6.1.1–2 and Appendix A. Connect the relational readings to
ABNF expressions over the common HTTP grammar. A receiver applies the
cardinality test *after* removing empty slots.
-/

namespace Http.ListRule
open Abnf Matches

private def nextExpr (e : Expr) : Expr :=
  .seq (.ref "ows") (.seq (.range 44 44) (.seq (.ref "ows") e))

/-- §5.6.1.1 with at least one element. After the first member, use
the predecessor of each finite bound for the repeated separator block. -/
def countedExpr (tail : Bounds) (e : Expr) : Expr :=
  .seq e (.rep tail.minimum tail.maximum (nextExpr e))

def nonemptyExpr (e : Expr) : Expr := countedExpr {} e

/-- Appendix A expansion of #element. -/
def senderExpr (e : Expr) : Expr := .rep 0 (some 1) (nonemptyExpr e)

/-- §5.6.1.2 expansion, independent of bounds on nonempty members. -/
def recipientExpr (e : Expr) : Expr := nonemptyExpr (.rep 0 (some 1) e)

private def Next (p : Octets → α → Prop) (s : Octets) (a : α) : Prop :=
  ∃ l r x, OWS l ∧ OWS r ∧ p x a ∧ s = l ++ 44 :: (r ++ x)

private theorem next_iff {p : Octets → α → Prop}
    (elem : ∀ x, Matches e x ↔ ∃ a, p x a) (s) :
    Matches (nextExpr e) s ↔ ∃ a, Next p s a := by
  have comma (w) : Matches (.range 44 44) w ↔ w = [44] := literal 44
  simp only [nextExpr, seq_iff, matches_ows, comma, elem]
  constructor
  · rintro ⟨l, _, hl, ⟨_, _, rfl, ⟨r, x, hr, ⟨a, ok⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨a, l, r, x, hl, hr, ok, rfl⟩
  · rintro ⟨a, l, r, x, hl, hr, ok, rfl⟩
    exact ⟨l, _, hl, ⟨_, _, rfl, ⟨r, x, hr, ⟨_, ok⟩, rfl⟩, rfl⟩, rfl⟩

private theorem tail_iff {p : Octets → α → Prop} :
    Separated p s xs ↔ ∃ x a t as, p x a ∧ Repeats (Next p) t as ∧ s = x ++ t ∧ xs = a :: as := by
  constructor
  · intro h
    induction h with
    | last first => exact ⟨_, _, [], [], first, .nil, by simp, rfl⟩
    | more first pre post _ ih =>
      obtain ⟨x, a, t, as, ok, rest, rfl, rfl⟩ := ih
      exact ⟨_, _, _, _, first, .cons ⟨_, _, _, pre, post, ok, rfl⟩ rest, by simp, rfl⟩
  · rintro ⟨x, a, t, as, first, tail, rfl, rfl⟩
    induction tail generalizing x a with
    | nil => simpa using Separated.last first
    | cons next _ ih =>
      obtain ⟨l, r, y, pre, post, ok, rfl⟩ := next
      simpa using Separated.more first pre post (ih y _ ok)

private theorem counted_iff {p : Octets → α → Prop} (elem : ∀ x, Matches e x ↔ ∃ a, p x a) :
    Matches (countedExpr b e) s ↔ ∃ a as, b.Allows as.length ∧ Separated p s (a :: as) := by
  simp only [countedExpr, seq_iff, elem, repetition_iff (next_iff elem), tail_iff, Bounds.Allows]
  constructor
  · rintro ⟨x, t, ⟨a, first⟩, ⟨as, lo, hi, tail⟩, rfl⟩
    exact ⟨a, as, ⟨lo, hi⟩, x, a, t, as, first, tail, rfl, rfl⟩
  · rintro ⟨a, as, ⟨lo, hi⟩, x, b, t, bs, first, tail, rfl, eq⟩
    cases eq
    exact ⟨x, t, ⟨_, first⟩, ⟨_, lo, hi, tail⟩, rfl⟩

/-- The sender expansion counts members, not occurrences of the comma
byte. It works also for a fixed count of one or inconsistent bounds. -/
theorem counted_sender_iff {p : Octets → α → Prop}
    (elem : ∀ x, Matches e x ↔ ∃ a, Member p x a) :
    Matches (countedExpr b e) s ↔
      ∃ xs, Sends p ⟨b.minimum + 1, b.maximum.map Nat.succ⟩ s xs := by
  have bounds (a : α) (as : List α) :
      Bounds.Allows ⟨b.minimum + 1, b.maximum.map Nat.succ⟩ (a :: as).length ↔
        b.Allows as.length := by
    unfold Bounds.Allows
    cases b.maximum <;> simp
  rw [counted_iff elem]
  constructor
  · rintro ⟨a, as, ok, read⟩
    exact ⟨_, (bounds a as).mpr ok, .inr read⟩
  · rintro ⟨_ | ⟨a, as⟩, ok, read⟩
    · simp [Bounds.Allows] at ok
    · exact ⟨a, as, (bounds a as).mp ok, read.resolve_left (by simp)⟩

theorem nonempty_iff {p : Octets → α → Prop} (elem : ∀ x, Matches e x ↔ ∃ a, p x a) :
    Matches (nonemptyExpr e) s ↔ ∃ xs, Separated p s xs := by
  rw [nonemptyExpr, counted_iff elem]
  constructor
  · exact fun ⟨_, _, _, read⟩ => ⟨_, read⟩
  · rintro ⟨_ | ⟨a, as⟩, h⟩
    · cases h
    · exact ⟨a, as, by simp [Bounds.Allows], h⟩

/-- The premise connects the chosen element to a *nonempty* reading.
This prevents an underlying nullable production from bypassing §5.6.1.1. -/
theorem sender_iff {p : Octets → α → Prop} (elem : ∀ x, Matches e x ↔ ∃ a, Member p x a) :
    Matches (senderExpr e) s ↔ ∃ xs, Sends p {} s xs := by
  rw [senderExpr, opt_iff, nonempty_iff elem]
  simp [Sends, Bounds.Allows, exists_or]

theorem recipient_iff {p : Octets → α → Prop} (elem : ∀ x, Matches e x ↔ ∃ a, Member p x a) :
    Matches (recipientExpr e) s ↔ ∃ budget xs, Receives p {} budget s xs := by
  have optional (x) : Matches (.rep 0 (some 1) e) x ↔ ∃ v, Optional p x v := by
    rw [opt_iff, elem]
    constructor
    · rintro (empty | ⟨a, ok⟩)
      · exact ⟨none, empty⟩
      · exact ⟨some a, ok⟩
    · rintro ⟨_ | a, h⟩
      · exact .inl h
      · exact .inr ⟨_, h⟩
  rw [recipientExpr, nonempty_iff optional]
  constructor
  · rintro ⟨parts, h⟩
    exact ⟨vacancies parts, _, by simp [Bounds.Allows], _, h, Nat.le_refl _, rfl⟩
  · rintro ⟨_, _, _, parts, ok, _⟩
    exact ⟨parts, ok⟩

/-- §5.6.1.2 example-list, also used for connection options. -/
def TokenMember (s t : Octets) : Prop := Token s ∧ s = t

theorem token_iff (x) : Matches (.ref "token") x ↔ ∃ a, Member TokenMember x a := by
  rw [matches_token]
  exact ⟨fun h => ⟨_, h.1, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩

end Http.ListRule
