import Http.Lexical

/-!
# The list extension
RFC 9110 §§5.5–5.6.1.2. A field definition supplies the member
language. It can consume its own commas, for instance in a quoted
string. Keep the number of empty slots separate from cardinality.
-/

namespace Http

structure Bounds where
  minimum : Nat := 0
  maximum : Option Nat := none
  deriving DecidableEq, Repr

def Bounds.Allows (b : Bounds) (n : Nat) : Prop :=
  b.minimum ≤ n ∧ ∀ m, b.maximum = some m → n ≤ m

namespace ListRule

/-- An occurrence consumes at least one byte, even if the underlying
production is nullable. A quoted empty string is a real occurrence. -/
def Member (p : Octets → α → Prop) (x : Octets) (a : α) : Prop := x ≠ [] ∧ p x a

def Optional (p : Octets → α → Prop) (x : Octets) : Option α → Prop
  | none => x = []
  | some a => Member p x a

/-- Nonempty sequence of grammatical slots. The boundary of a member
is chosen by its grammar, never by splitting on every comma. -/
inductive Separated (p : Octets → α → Prop) : Octets → List α → Prop where
  | last : p x a → Separated p x [a]
  | more : p x a → OWS l → OWS r → Separated p y as →
      Separated p (x ++ l ++ 44 :: (r ++ y)) (a :: as)

theorem Separated.nonempty (h : Separated p s xs) : xs ≠ [] := by cases h <;> simp

/-- Every separator consumes at least one octet. This bounds even a
sequence of entirely empty slots, independently of the member grammar. -/
theorem Separated.length_le (h : Separated p s xs) : xs.length ≤ s.length + 1 := by
  induction h with
  | last => simp
  | more _ _ _ _ ih =>
    simp only [List.length_append, List.length_cons]
    omega

theorem Separated.join (a : Separated p x xs) (b : Separated p y ys)
    (hl : OWS l) (hr : OWS r) :
    Separated p (x ++ l ++ 44 :: (r ++ y)) (xs ++ ys) := by
  induction a with
  | last first => exact .more first hl hr b
  | more first pre post _ ih => simpa using Separated.more first pre post ih

/-- §5.6.1.1. The completely absent expansion is allowed at minimum
zero. A sender cannot emit any vacant element in a nonempty sequence. -/
def Sends (p : Octets → α → Prop) (b : Bounds) (s : Octets) (xs : List α) : Prop :=
  b.Allows xs.length ∧ ((s = [] ∧ xs = []) ∨ Separated (Member p) s xs)

/-- An empty input to #element has no elements and costs nothing.
In the presence of separators, count all empty slots, including the
initial and final ones. The RFC does not fix a numeric budget. -/
def vacancies (parts : List (Option α)) : Nat :=
  match parts with
  | [none] => 0
  | _ => parts.countP Option.isNone

theorem Separated.vacancies_le (h : Separated (Optional p) s slots) :
    vacancies slots ≤ s.length + 1 := by
  apply Nat.le_trans _ h.length_le
  rcases slots with _ | ⟨_ | _, _ | _⟩ <;>
    first | exact List.countP_le_length | exact Nat.zero_le _

/-- §5.6.1.2. `budget` describes the tolerance being specified, not a
universal limit on conforming recipients. Only actual members count. -/
def Receives (p : Octets → α → Prop) (b : Bounds) (budget : Nat)
    (s : Octets) (xs : List α) : Prop :=
  b.Allows xs.length ∧ ∃ parts, Separated (Optional p) s parts ∧
    vacancies parts ≤ budget ∧ parts.filterMap id = xs

theorem Receives.mono (h : Receives p b n s xs) (le : n ≤ m) : Receives p b m s xs := by
  obtain ⟨count, parts, read, ok, eq⟩ := h
  exact ⟨count, parts, read, Nat.le_trans ok le, eq⟩

theorem Separated.lift (h : Separated (Member p) s xs) :
    Separated (Optional p) s (xs.map some) := by
  induction h with
  | last first => exact .last first
  | more first pre post _ ih => exact .more first pre post ih

private theorem no_vacancy (xs : List α) : vacancies (xs.map some) = 0 := by
  cases xs <;> simp [vacancies, List.countP_eq_zero]

theorem Sends.receive (h : Sends p b s xs) (budget : Nat) : Receives p b budget s xs := by
  obtain ⟨count, ⟨rfl, rfl⟩ | seq⟩ := h
  · exact ⟨count, [none], .last rfl, Nat.zero_le _, rfl⟩
  · exact ⟨count, _, seq.lift, by rw [no_vacancy]; exact Nat.zero_le _, by simp⟩

private theorem unlift (h : Separated (Optional p) s parts) (no : none ∉ parts) :
    Separated (Member p) s (parts.filterMap id) := by
  induction h with
  | @last x a first =>
    cases a with
    | none => simp at no
    | some => exact .last first
  | @more x a l r y as first pre post _ ih =>
    cases a with
    | none => simp at no
    | some => exact .more first pre post (ih fun m => no (List.mem_cons_of_mem _ m))

/-- A zero vacancy budget gives exactly the sender language. This is
a mathematical endpoint, not a recommendation for a deployed receiver. -/
theorem receives_zero_iff : Receives p b 0 s xs ↔ Sends p b s xs := by
  refine ⟨?_, fun h => h.receive _⟩
  rintro ⟨count, parts, read, zero, rfl⟩
  refine ⟨count, ?_⟩
  by_cases vacant : parts = [none]
  · subst parts
    cases read with
    | last empty => exact .inl ⟨empty, rfl⟩
    | more _ _ _ rest => exact (rest.nonempty rfl).elim
  · have eq : parts.countP Option.isNone = 0 := by
      rcases parts with _ | ⟨_ | _, _ | _⟩ <;> simp_all [vacancies]
    exact .inr (unlift read fun m => List.countP_eq_zero.mp eq none m rfl)

/-- A safe merge theorem for sender lists. The inputs must each have
a member and the combined cardinality must be permitted. Whitespace
on either side of the new comma is arbitrary. -/
theorem Sends.join (a : Sends p b x xs) (c : Sends p b y ys)
    (hx : xs ≠ []) (hy : ys ≠ []) (size : b.Allows (xs.length + ys.length))
    (hl : OWS l) (hr : OWS r) : Sends p b (x ++ l ++ 44 :: (r ++ y)) (xs ++ ys) := by
  refine ⟨by rwa [List.length_append], .inr ?_⟩
  exact (a.2.resolve_left fun h => hx h.2).join (c.2.resolve_left fun h => hy h.2) hl hr

/-- Joining already tolerated lists can turn the spelling of a zero
list into a vacant slot. Account for that extra cost explicitly. -/
theorem Receives.join {p : Octets → α → Prop} (a : Receives p b n x xs) (c : Receives p b m y ys)
    (size : b.Allows (xs.length + ys.length)) (hl : OWS l) (hr : OWS r) :
    Receives p b (n + m + (if x.isEmpty then 1 else 0) + (if y.isEmpty then 1 else 0))
      (x ++ l ++ 44 :: (r ++ y)) (xs ++ ys) := by
  obtain ⟨_, left, hx, bx, rfl⟩ := a
  obtain ⟨_, right, hy, by', rfl⟩ := c
  refine ⟨by rwa [List.length_append], _, hx.join hy hl hr, ?_, List.filterMap_append⟩
  have cost {s ps k} (h : Separated (Optional p) s ps) (ok : vacancies ps ≤ k) :
      ps.countP Option.isNone ≤ k + (if s.isEmpty then 1 else 0) := by
    by_cases e : ps = [none]
    · subst ps
      cases h with
      | last empty => simp [show s = [] from empty]
      | more _ _ _ rest => exact (rest.nonempty rfl).elim
    · have le : ps.countP Option.isNone ≤ k := by
        rcases ps with _ | ⟨_ | _, _ | _⟩ <;> simp_all [vacancies]
      omega
  have a := cost hx bx
  have c := cost hy by'
  have upper (ps : List (Option α)) : vacancies ps ≤ ps.countP Option.isNone := by
    unfold vacancies
    split <;> simp
  apply Nat.le_trans (upper _)
  rw [List.countP_append]
  omega

end ListRule
end Http
