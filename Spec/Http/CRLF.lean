import Http.Octets

/-!
# CRLF separation in binary data
RFC 9110 §8.3.3 and RFC 2046 §5.1.1. A lone CR or LF remains part
of a line. In particular no newline conversion takes place within
an encapsulated body. The last line can be empty.
-/

namespace Http.Multipart

def crlf : Octets := [13, 10]

inductive Lines : Octets → List Octets → Prop where
  | empty : Lines [] [[]]
  | breakLine : Lines s ls → Lines (13 :: 10 :: s) ([] :: ls)
  | byte : (b = 13 → s.head? ≠ some 10) → Lines s (l :: ls) →
      Lines (b :: s) ((b :: l) :: ls)

theorem Lines.nonempty (h : Lines s ls) : ls ≠ [] := by cases h <;> simp

theorem Lines.total (s : Octets) : ∃ l ls, Lines s (l :: ls) := by
  match s with
  | [] => exact ⟨_, _, .empty⟩
  | [b] => exact ⟨_, _, .byte (by simp) .empty⟩
  | b :: c :: rest =>
    by_cases h : b = 13 ∧ c = 10
    · obtain ⟨rfl, rfl⟩ := h
      obtain ⟨_, _, ok⟩ := total rest
      exact ⟨_, _, .breakLine ok⟩
    · obtain ⟨_, _, ok⟩ := total (c :: rest)
      exact ⟨_, _, .byte (by simpa using h) ok⟩

theorem Lines.unique (a : Lines s xs) (b : Lines s ys) : xs = ys := by
  induction a generalizing ys with
  | empty => cases b; rfl
  | breakLine _ ih =>
    cases b with
    | breakLine h => rw [ih h]
    | byte invalid => exact (invalid rfl rfl).elim
  | byte valid _ ih =>
    cases b with
    | breakLine => exact (valid rfl rfl).elim
    | byte _ h => cases ih h; rfl

theorem Lines.lossless (h : Lines s ls) : List.intercalate crlf ls = s := by
  induction h with
  | empty => rfl
  | breakLine h ih => rw [List.intercalate_cons_of_ne_nil h.nonempty, ih]; rfl
  | @byte _ _ _ ls _ _ ih =>
    cases ls with
    | nil => rw [List.intercalate_singleton] at *; rw [ih]
    | cons => rw [List.intercalate_cons_cons] at *; rw [← ih]; rfl

/-- A CRLF inserted between arbitrary octet strings adds exactly one
line break, including when the first ends in CR or the next begins in LF. -/
theorem Lines.join (a : Lines x xs) (b : Lines y ys) :
    Lines (x ++ crlf ++ y) (xs ++ ys) := by
  induction a with
  | empty => exact .breakLine b
  | breakLine _ ih => exact .breakLine ih
  | @byte c s _ _ valid _ ih =>
    apply Lines.byte _ ih
    cases s <;> simp_all [crlf]

/-- Removing the line breaks preserves the relative order of every
remaining octet. -/
theorem Lines.flatten_sublist (h : Lines s ls) : ls.flatten.Sublist s := by
  induction h with
  | empty => exact .slnil
  | breakLine _ ih => exact .cons _ (.cons _ ih)
  | byte _ _ ih => exact .cons_cons _ ih

theorem Lines.each (h : Lines s ls) : ∀ l ∈ ls, Lines l [l] := by
  induction h with
  | empty => simpa using Lines.empty
  | breakLine _ ih => exact List.forall_mem_cons.mpr ⟨.empty, ih⟩
  | @byte b s l ls safe tail ih =>
    obtain ⟨one, rest⟩ := List.forall_mem_cons.mp ih
    refine List.forall_mem_cons.mpr ⟨.byte ?_ one, rest⟩
    intro cr lf
    apply safe cr
    rw [← tail.lossless]
    cases ls <;> simp [List.intercalate_cons_cons, List.head?_append, lf]

theorem Lines.reassemble (ne : ls ≠ []) (single : ∀ l ∈ ls, Lines l [l]) :
    Lines (List.intercalate crlf ls) ls := by
  induction ls with
  | nil => contradiction
  | cons l ls ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp single
    cases ls with
    | nil => rw [List.intercalate_singleton]; exact first
    | cons =>
      rw [List.intercalate_cons_cons]
      exact first.join (ih (by simp) rest)

end Http.Multipart
