import Http.Lexical

/-!
# Maximal runs
A token or whitespace prefix is determined by its alphabet and the
following delimiter. Useful at §§5.5, 5.6.1, 5.6.6 and 8.3.1.
-/

namespace Http

/-- End of input or an item outside the alphabet. This applies both
to runs of octets and to continuation lines inside a MIME part. -/
def Stops (p : α → Bool) (s : List α) : Prop :=
  ∀ b, s.head? = some b → p b = false

theorem Stops.nil : Stops p [] := by simp [Stops]

theorem Stops.cons (h : p b = false) : Stops p (b :: bs) := by simp [Stops, h]

theorem Stops.drop (p : α → Bool) (s : List α) : Stops p (s.dropWhile p) := by
  intro b h
  have stop := List.head?_dropWhile_not p s
  rw [h] at stop
  exact stop

theorem Stops.split (stop : Stops p y) (ok : ∀ b ∈ x, p b) :
    (x ++ y).takeWhile p = x ∧ (x ++ y).dropWhile p = y := by
  rw [List.takeWhile_append_of_pos ok, List.dropWhile_append_of_pos ok]
  cases y with
  | nil => simp
  | cons b bs => simp [stop b rfl]

theorem Stops.unique (l : Stops p y) (r : Stops p v)
    (xok : ∀ b ∈ x, p b) (uok : ∀ b ∈ u, p b) (eq : x ++ y = u ++ v) : x = u ∧ y = v := by
  obtain ⟨a, b⟩ := l.split xok
  obtain ⟨c, d⟩ := r.split uok
  rw [eq] at a b
  exact ⟨a.symm.trans c, b.symm.trans d⟩

theorem Token.split (h : Token x) (stop : Stops tchar y) :
    (x ++ y).takeWhile tchar = x ∧ (x ++ y).dropWhile tchar = y :=
  stop.split h.2

theorem Token.not_start (h : Token x) (no : tchar b = false) : x ++ y ≠ b :: z := by
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil h.1
  intro eq
  obtain rfl := (List.cons.inj eq).1
  simp [h.2 c List.mem_cons_self] at no

theorem Token.stops_wsp (h : Token x) (y : Octets) : Stops wsp (x ++ y) := by
  have sep : ∀ b, tchar b → wsp b = false := by decide +kernel
  obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_ne_nil h.1
  exact .cons (sep _ (h.2 b List.mem_cons_self))

end Http
