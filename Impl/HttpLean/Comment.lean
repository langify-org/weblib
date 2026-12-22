import Http.Comment

/-!
# Recognize nested comments in one pass
RFC 9110 §§5.6.4–5.6.5. The scanner keeps a depth counter and a reversed
event stream. Neither the runtime call stack nor the grammar bounds nesting.
-/

namespace Http.Comment

private def scan : Octets → Nat → List Event → Option (List Event)
  | [], _, _ => none
  | b :: bs, depth, acc =>
    if b = 40 then scan bs (depth + 1) (.enter :: acc)
    else if b = 41 then
      match depth with
      | 0 => if bs.isEmpty then some acc.reverse else none
      | n+1 => scan bs n (.leave :: acc)
    else if b = 92 then
      match bs with
      | [] => none
      | c :: cs => if fieldOctet c then scan cs depth (.text (.pair c) :: acc) else none
    else if ctext b then scan bs depth (.text (.plain b) :: acc) else none

/-- A remainder completes the current body, then each enclosing body. -/
private inductive Pending : Nat → Octets → List Event → Prop where
  | last : Body x xs → Pending 0 (x ++ [41]) xs
  | more : Body x xs → Pending n y ys → Pending (n+1) (x ++ 41 :: y) (xs ++ .leave :: ys)

private theorem Pending.prepend (a : Body x xs) (b : Pending n y ys) :
    Pending n (x ++ y) (xs ++ ys) := by
  cases b with
  | last h => simpa using Pending.last (a.append h)
  | more h t => simpa using Pending.more (a.append h) t

private theorem scan_sound (h : scan s n acc = some out) :
    ∃ events, Pending n s events ∧ out = acc.reverse ++ events := by
  induction s, n, acc using scan.induct with
  | case1 => contradiction
  | case2 bs depth acc ih =>
    obtain ⟨events, ok, eq⟩ := ih (by rw [scan.eq_def] at h; simpa using h)
    cases ok with
    | more first tail =>
      refine ⟨.enter :: _, ?_, by simpa using eq⟩
      simpa using (Pending.prepend (Body.nest first .nil) tail)
  | case3 bs acc _ =>
    rw [scan.eq_def] at h
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], .last .nil, by simp⟩
  | case5 bs acc n _ ih =>
    obtain ⟨events, ok, eq⟩ := ih (by rw [scan.eq_def] at h; simpa using h)
    exact ⟨_, .more .nil ok, by simpa using eq⟩
  | case4 | case6 | case8 | case10 => rw [scan.eq_def] at h; simp_all
  | case7 depth acc c cs good _ _ ih =>
    obtain ⟨events, ok, eq⟩ := ih (by rw [scan.eq_def] at h; simpa [good] using h)
    exact ⟨_, .prepend (.text (f := .pair c) good .nil) ok, by simpa using eq⟩
  | case9 b bs depth acc op cl esc good ih =>
    obtain ⟨events, ok, eq⟩ := ih (by rw [scan.eq_def] at h; simpa [op, cl, esc, good] using h)
    exact ⟨_, .prepend (.text (f := .plain b) good .nil) ok, by simpa using eq⟩

private theorem consume (h : Body x xs) (tail : Octets) (depth : Nat) (acc : List Event) :
    scan (x ++ tail) depth acc = scan tail depth (xs.reverse ++ acc) := by
  induction h generalizing depth tail acc with
  | nil => rfl
  | @text _ _ f good _ ih =>
    rw [scan.eq_def]
    cases f with
    | plain b =>
      have ht : ctext b := good
      simp [Fragment.Valid, ctext] at good
      simp [Fragment.spell, ht, good, ih]
    | pair b => simp [Fragment.spell, show fieldOctet b from good, ih]
  | nest _ _ left right =>
    simp only [List.cons_append, List.append_assoc]
    rw [scan.eq_def]
    simp only [↓reduceIte, left]
    rw [scan.eq_def]
    simp [right]

/-- Parse exactly one complete comment. Call only in a position where
the enclosing grammar admits a comment. -/
def parse : Octets → Option (List Event)
  | [] => none
  | b :: bs => if b = 40 then scan bs 0 [] else none

theorem parse_iff : parse s = some events ↔ Reads s events := by
  constructor
  · intro h
    cases s with
    | nil => contradiction
    | cons b bs =>
      rw [parse] at h
      split at h
      · subst b
        obtain ⟨xs, ok, rfl⟩ := scan_sound h
        cases ok with
        | last body => exact ⟨_, rfl, body⟩
      · contradiction
  · rintro ⟨inner, rfl, h⟩
    rw [parse, ite_eq_left rfl, consume h, scan.eq_def]
    simp

theorem rejected_iff : parse s = none ↔ ¬Syntax "comment" s := by
  rw [syntax_iff]
  simp only [← parse_iff]
  cases parse s <;> simp

end Http.Comment
