import Http.ListGrammar
import Http.Span
import Http.Quoted

/-!
# Boundaries of comma-separated members
RFC 9110 §§5.5 and 5.6.1. Member languages such as tokens and
quoted strings distinguish commas used as data from list separators.
The generic list grammar itself makes no determinism assumption.
-/

namespace Http.ListRule

def Boundary (s : Octets) : Prop := s = [] ∨ ∃ l t, OWS l ∧ s = l ++ 44 :: t

theorem Boundary.stops (h : Boundary s) : Stops tchar s := by
  rcases h with rfl | ⟨l, t, ok, rfl⟩
  · exact .nil
  · cases l with
    | nil => exact .cons (by decide)
    | cons b bs =>
      have excl : ∀ b, wsp b → tchar b = false := by decide +kernel
      exact .cons (excl b (ok _ List.mem_cons_self))

/-- If members have no initial OWS, removing leading whitespace from
a valid list only changes the allocation around an empty first slot. -/
theorem Separated.drop_ows {p : Octets → α → Prop}
    (starts : ∀ {x a}, Member p x a → Stops wsp x)
    (h : Separated (Optional p) s parts) : Separated (Optional p) (s.dropWhile wsp) parts := by
  have keep {x a} (m : Member p x a) (t) : (x ++ t).dropWhile wsp = x ++ t := by
    obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_ne_nil m.1
    simp [(starts m) b rfl]
  cases h with
  | @last x a ok =>
    cases a with
    | none =>
      rw [show s = [] from ok]
      exact .last rfl
    | some a =>
      rw [show s.dropWhile wsp = s by simpa using keep ok []]
      exact .last ok
  | @more x a l r y as ok hl hr tail =>
    rw [List.append_assoc]
    cases a with
    | none =>
      rw [show x = [] from ok, List.nil_append, List.dropWhile_append_of_pos hl,
        List.dropWhile_cons_of_neg (by decide)]
      exact .more (x := []) (l := []) rfl (by simp [OWS]) hr tail
    | some a =>
      rw [keep ok, ← List.append_assoc]
      exact .more ok hl hr tail

/-- A reusable grammar that can keep commas as data inside quotes. -/
theorem quoted_iff (x) : Matches (.ref "quoted-string") x ↔ ∃ q, Member Quoted.Reads x q := by
  rw [Quoted.matches_iff]
  constructor
  · rintro ⟨q, ok, rfl⟩
    exact ⟨q, by simp [Quoted.spell], ok, rfl⟩
  · exact fun ⟨q, _, h⟩ => ⟨q, h⟩

end Http.ListRule
