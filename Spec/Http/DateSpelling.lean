import Http.DateSyntax

/-!
# Unambiguous HTTP-date spellings
RFC 9110 §5.6.7. The three top-level languages have disjoint lengths.
Within a language fixed-width suffixes determine every cut, even
after a weekday of variable width. The two asctime day forms have
different first octets.
-/

namespace Http.Date
open Abnf

/-- A fixed-width, uniquely decodable block of the generated printer. -/
private structure Block (α : Type) (n : Nat) where
  spell : α → Word
  width : ∀ a, (spell a).length = n
  unique : ∀ a b, spell a = spell b → a = b

private def Block.seq (x : Block α n) (y : Block β m) : Block (α × β) (n+m) where
  spell p := x.spell p.1 ++ y.spell p.2
  width _ := by simp [x.width, y.width]
  unique a b eq := by
    obtain ⟨left, right⟩ := List.append_inj eq (by rw [x.width, x.width])
    exact Prod.ext (x.unique _ _ left) (y.unique _ _ right)

local infixr:70 " ⋄ " => Block.seq

private def atom (b : Nat) : Block (Literal b) 1 where
  spell c := [c.val]
  width _ := rfl
  unique _ _ h := Subtype.ext (List.cons.inj h).1

private def digits (n : Nat) : Block (Digits n) n where
  spell v := v.toList.flatMap fun d => [d.val]
  width _ := by simp
  unique a b h := by
    have eq (v : Digits n) : (v.toList.flatMap fun d => [d.val]) = v.toList.map Subtype.val :=
      by rw [List.map_eq_flatMap]
    rw [eq, eq, List.map_inj_right (fun _ _ => Subtype.ext), Vector.toList_inj] at h
    exact h

private def label (t : Labels α n) (f : α → Word)
    (width : ∀ i, (f (t.get i)).length = 3 := by decide +kernel)
    (diff : ∀ i j, f (t.get i) = f (t.get j) → i = j := by decide +kernel) :
    Block α 3 where
  spell := f
  width a := by simpa [t.get_index] using width (t.index a)
  unique a b eq := by
    have same := diff (t.index a) (t.index b) (by simpa [t.get_index] using eq)
    simpa [t.get_index] using congrArg t.get same

private def mon := label Labels.months month.render
private def dow := label Labels.shortDays shortName.render
private def sp := atom 32
private def zone := atom 71 ⋄ atom 77 ⋄ atom 84
private def clock := digits 2 ⋄ atom 58 ⋄ digits 2 ⋄ atom 58 ⋄ digits 2

private def day3 : Block (Sum (Digits 2) (Literal 32 × Digits 1)) 2 :=
  let left := digits 2
  let right := sp ⋄ digits 1
  have sep (v : Digits 2) (w : Literal 32 × Digits 1) : left.spell v ≠ right.spell w := by
    change (v.toList.flatMap fun d => [d.val]) ≠ w.1.val :: _
    have ne : v.toList ≠ [] := by simp
    obtain ⟨d, ds, e⟩ := List.exists_cons_of_ne_nil ne
    rw [e, List.flatMap_cons]
    intro h
    have eq : d.val = w.1.val := (List.cons.inj h).1
    have := d.property
    have := w.1.property
    omega
  { spell := Sum.elim left.spell right.spell
    width := by rintro (v|v); exact left.width v; exact right.width v
    unique := by
      rintro (a|a) (b|b) h
      · exact congrArg _ (left.unique a b h)
      · exact (sep a b h).elim
      · exact (sep b a h.symm).elim
      · exact congrArg _ (right.unique a b h) }

private def preferred := dow ⋄ atom 44 ⋄ sp ⋄ (digits 2 ⋄ sp ⋄ mon ⋄ sp ⋄ digits 4) ⋄
  sp ⋄ clock ⋄ sp ⋄ zone

private def ansi := dow ⋄ sp ⋄ (mon ⋄ sp ⋄ day3) ⋄ sp ⋄ clock ⋄ sp ⋄ digits 4

private def obsoleteRest := atom 44 ⋄ sp ⋄ (digits 2 ⋄ atom 45 ⋄ mon ⋄ atom 45 ⋄ digits 2) ⋄
  sp ⋄ clock ⋄ sp ⋄ zone

private theorem long_unique (x y : longName.Value) (h : longName.render x = longName.render y) :
    x = y := by
  have distinct : ∀ i j, longName.render (Labels.longDays.get i) =
      longName.render (Labels.longDays.get j) → i = j := by decide +kernel
  have eq := distinct (Labels.longDays.index x) (Labels.longDays.index y)
    (by simpa [Labels.get_index] using h)
  simpa [Labels.get_index] using congrArg Labels.longDays.get eq

private def oldHead (v : rfc850.Value) : longName.Value := v.1

private theorem restWidth (v : rfc850.Value) : (obsoleteRest.spell v.2).length = 24 :=
  obsoleteRest.width v.2

private theorem old_unique (x y : rfc850.Value) (h : rfc850.render x = rfc850.render y) :
    x = y := by
  change longName.render (oldHead x) ++ obsoleteRest.spell x.2 =
    longName.render (oldHead y) ++ obsoleteRest.spell y.2 at h
  obtain ⟨a,b⟩ := List.append_inj h (by
    have := congrArg List.length h
    rw [List.length_append, List.length_append, restWidth x, restWidth y] at this
    omega)
  exact Prod.ext (long_unique _ _ a) (obsoleteRest.unique _ _ b)

theorem imf_length (v : imf.Value) : (imf.render v).length = 29 := preferred.width v

theorem asctime_length (v : asctime.Value) : (asctime.render v).length = 24 := ansi.width v

theorem rfc850_length (v : rfc850.Value) :
    30 ≤ (rfc850.render v).length ∧ (rfc850.render v).length ≤ 33 := by
  have bound : ∀ i, let n := (longName.render (Labels.longDays.get i)).length
                    6 ≤ n ∧ n ≤ 9 := by decide +kernel
  have len : 6 ≤ (longName.render (oldHead v)).length ∧ (longName.render (oldHead v)).length ≤ 9 := by
    simpa [Labels.get_index] using bound (Labels.longDays.index (oldHead v))
  have eq : rfc850.render v = longName.render (oldHead v) ++ obsoleteRest.spell v.2 := rfl
  rw [eq, List.length_append, restWidth v]
  omega

theorem unambiguous (a b : syntaxTree.Value)
    (h : syntaxTree.render a = syntaxTree.render b) : a = b := by
  have diff (x : imf.Value) (y : rfc850.Value) : imf.render x ≠ rfc850.render y := by
    intro eq
    have := rfc850_length y
    rw [← eq, imf_length] at this
    omega
  have sep (x : imf.Value) (y : asctime.Value) : imf.render x ≠ asctime.render y := by
    intro eq
    have := congrArg List.length eq
    rw [imf_length, asctime_length] at this
    contradiction
  have other (x : rfc850.Value) (y : asctime.Value) : rfc850.render x ≠ asctime.render y := by
    intro eq
    have := rfc850_length x
    rw [eq, asctime_length] at this
    omega
  change Sum imf.Value (Sum rfc850.Value asctime.Value) at a b
  rcases a with x | x | x <;> rcases b with y | y | y
  · exact congrArg Sum.inl (preferred.unique x y h)
  · exact (diff x y h).elim
  · exact (sep x y h).elim
  · exact (diff y x h.symm).elim
  · exact congrArg Sum.inr (congrArg Sum.inl (old_unique x y h))
  · exact (other x y h).elim
  · exact (sep y x h.symm).elim
  · exact (other y x h.symm).elim
  · exact congrArg Sum.inr (congrArg Sum.inr (ansi.unique x y h))

def spell (v : syntaxTree.Value) : Octets := renderOctets syntaxTree v

@[simp] theorem spell_word (v : syntaxTree.Value) :
    (spell v).map UInt8.toNat = syntaxTree.render v := renderOctets_word syntaxTree v

theorem spell_unique {x y} (h : spell x = spell y) : x = y := by
  apply unambiguous
  rw [← spell_word, ← spell_word y, h]

theorem syntax_iff : Syntax "HTTP-date" s ↔ ∃ v, s = spell v :=
  syntax_render_iff syntaxTree

end Http.Date
