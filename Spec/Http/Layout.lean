import Http.Parameters
import Http.Span

/-!
# Ambiguity at an empty parameter
RFC 9110 §5.6.6. In `; ;` either semicolon can own the intervening
space. Move the entire span to the preceding empty slot. This changes
neither the octets nor any entry. The resulting layout is unique.
-/

namespace Http

theorem ParameterValue.Valid.split {v w : ParameterValue}
    (a : v.Valid) (b : w.Valid) (l : Stops tchar x) (r : Stops tchar y)
    (eq : v.spell ++ x = w.spell ++ y) : v = w ∧ x = y := by
  cases v with
  | token t =>
    cases w with
    | token u =>
      obtain ⟨rfl, rfl⟩ := l.unique r (show Token t from a).2 (show Token u from b).2 eq
      exact ⟨rfl, rfl⟩
    | quoted q => exact ((show Token t from a).not_start (b := 34) (by decide) eq).elim
  | quoted p =>
    cases w with
    | token t => exact ((show Token t from b).not_start (b := 34) (by decide) eq.symm).elim
    | quoted q =>
      obtain ⟨rfl, rfl⟩ := Quoted.prefix_free a b eq
      exact ⟨rfl, rfl⟩

theorem Parameter.Valid.split {p q : Parameter} (hp : p.Valid) (hq : q.Valid)
    (l : Stops tchar x) (r : Stops tchar y)
    (eq : p.spell ++ x = q.spell ++ y) : p = q ∧ x = y := by
  obtain ⟨k, v⟩ := p
  obtain ⟨m, w⟩ := q
  simp only [Parameter.spell, List.append_assoc, List.cons_append] at eq
  have stop (z) : Stops tchar (61 :: z) := .cons (by decide)
  obtain ⟨key, tail⟩ := (stop _).unique (stop _) hp.1.2 hq.1.2 eq
  obtain ⟨value, rest⟩ := hp.2.split hq.2 l r (List.cons.inj tail).2
  exact ⟨by simp_all, rest⟩

namespace Parameters

def leading : Parameters → Octets
  | [] => []
  | a :: _ => a.before

/-- A layout convention, independent of the accepted language. -/
def Packed : Parameters → Prop
  | [] => True
  | a :: as => (a.item = none → leading as = []) ∧ Packed as

private def strip : Parameters → Parameters
  | [] => []
  | a :: as => {a with before := []} :: as

def pack : Parameters → Parameters
  | [] => []
  | a :: as =>
    let tail := pack as
    if a.item = none then
      {a with after := a.after ++ leading tail} :: strip tail
    else a :: tail

@[simp] theorem spell_cons (a : Slot) (as : Parameters) :
    spell (a :: as) = a.spell ++ as.spell := rfl

private theorem strip_spell (as : Parameters) :
    leading as ++ spell (strip as) = spell as := by
  cases as <;> simp [strip, leading, spell, Slot.spell]

/-- Reallocation preserves *every* byte including the whitespace. -/
@[simp] theorem spell_pack (as : Parameters) : spell (pack as) = spell as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [pack]
    dsimp only
    split
    · rename_i h
      simp [Slot.spell, h, strip_spell, ih]
    · rw [spell_cons, spell_cons, ih]

/-- Empty slots, duplicate names, the parameter order and the spelling of
every value are unchanged. -/
@[simp] theorem items_pack (as : Parameters) :
    (pack as).map Slot.item = as.map Slot.item := by
  have strip_items (ps : Parameters) : (strip ps).map Slot.item = ps.map Slot.item := by
    cases ps <;> rfl
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [pack]
    dsimp only
    split <;> simp [strip_items, ih]

theorem packed_pack (as : Parameters) : Packed (pack as) := by
  have noLead (ps : Parameters) : leading (strip ps) = [] := by cases ps <;> rfl
  have keep (ps : Parameters) : Packed (strip ps) ↔ Packed ps := by cases ps <;> rfl
  induction as with
  | nil => trivial
  | cons a as ih =>
    rw [pack]
    dsimp only
    split
    · exact ⟨fun _ => noLead _, (keep _).mpr ih⟩
    · exact ⟨by simp_all, ih⟩

theorem Valid.pack (h : Valid as) : Valid (pack as) := by
  have move (ps : Parameters) (good : Valid ps) : OWS (leading ps) ∧ Valid (strip ps) := by
    cases ps with
    | nil => exact ⟨by simp [OWS, leading], good⟩
    | cons a tail =>
      obtain ⟨ok, rest⟩ := List.forall_mem_cons.mp good
      exact ⟨ok.1, List.forall_mem_cons.mpr ⟨⟨by simp [OWS], ok.2⟩, rest⟩⟩
  induction as with
  | nil => exact h
  | cons a as ih =>
    obtain ⟨ok, rest⟩ := List.forall_mem_cons.mp h
    rw [Parameters.pack]
    dsimp only
    split
    · obtain ⟨pad, good⟩ := move _ (ih rest)
      exact List.forall_mem_cons.mpr ⟨⟨ok.1, ok.2.1.append pad, ok.2.2⟩, good⟩
    · exact List.forall_mem_cons.mpr ⟨ok, ih rest⟩

theorem Valid.stops (h : Valid as) : Stops tchar (spell as) := by
  cases as with
  | nil => exact .nil
  | cons a as =>
    have ok := (h _ List.mem_cons_self).1
    simp only [spell_cons, Slot.spell, List.append_assoc]
    cases e : a.before with
    | nil => exact .cons (by decide)
    | cons b bs =>
      rw [e] at ok
      have excl : ∀ b, wsp b → tchar b = false := by decide +kernel
      exact .cons (excl b (ok _ List.mem_cons_self))

theorem start (h : leading as = []) :
    spell as = [] ∨ ∃ rest, spell as = 59 :: rest := by
  cases as with
  | nil => exact .inl rfl
  | cons a as =>
    change a.before = [] at h
    right
    simp [Slot.spell, h]

/-- The remaining input immediately after the two OWS runs and semicolon. -/
def suffix (item : Option Parameter) (as : Parameters) : Octets :=
  match item with
  | none => spell as
  | some p => p.spell ++ spell as

theorem unfold_slot (a : Slot) (as : Parameters) :
    spell (a :: as) = a.before ++ 59 :: (a.after ++ suffix a.item as) := by
  cases e : a.item <;> simp [suffix, Slot.spell, e]

theorem Packed.after {a : Slot} (h : Packed (a :: as)) (ok : a.Valid) :
    Stops wsp (suffix a.item as) := by
  cases eq : a.item with
  | none =>
    rw [suffix]
    rcases start (h.1 eq) with empty | ⟨t, e⟩
    · rw [empty]; exact .nil
    · rw [e]; exact .cons (by decide)
  | some p =>
    simp only [suffix, Parameter.spell, List.append_assoc]
    exact (ok.2.2 p eq).1.stops_wsp _

private theorem distinguished {p : Parameter} (h : p.Valid) (lead : leading as = []) :
    spell as ≠ p.spell ++ rest := by
  rw [Parameter.spell, List.append_assoc]
  intro eq
  rcases start lead with e | ⟨t, e⟩
  · exact h.1.1 (List.append_eq_nil_iff.mp (eq.symm.trans e)).1
  · exact h.1.not_start (b := 59) (by decide) (eq.symm.trans e)

/-- The convention selects exactly one tree for each accepted spelling. -/
theorem Packed.unique (a : Packed as) (b : Packed bs) (ha : Valid as) (hb : Valid bs)
    (eq : spell as = spell bs) : as = bs := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons y ys => simp [spell, Slot.spell] at eq
  | cons x xs ih =>
    cases bs with
    | nil => simp [spell, Slot.spell] at eq
    | cons y ys =>
      obtain ⟨hx, hxs⟩ := List.forall_mem_cons.mp ha
      obtain ⟨hy, hys⟩ := List.forall_mem_cons.mp hb
      rw [unfold_slot, unfold_slot] at eq
      have semi (z) : Stops wsp (59 :: z) := .cons (by decide)
      obtain ⟨lead, body⟩ := (semi _).unique (semi _) hx.1 hy.1 eq
      obtain ⟨pad, rest⟩ := (a.after hx).unique (b.after hy) hx.2.1 hy.2.1 (List.cons.inj body).2
      have same : x.item = y.item ∧ spell xs = spell ys := by
        cases ex : x.item <;> cases ey : y.item <;> rw [ex, ey, suffix, suffix] at rest
        · exact ⟨rfl, rest⟩
        · exact (distinguished (hy.2.2 _ ey) (a.1 ex) rest).elim
        · exact (distinguished (hx.2.2 _ ex) (b.1 ey) rest.symm).elim
        · obtain ⟨rfl, e⟩ := (hx.2.2 _ ex).split (hy.2.2 _ ey)
            (Valid.stops hxs) (Valid.stops hys) rest
          exact ⟨rfl, e⟩
      have tail := ih a.2 b.2 hxs hys same.2
      rw [List.cons.injEq]
      refine ⟨?_, tail⟩
      have item := same.1
      cases x; cases y
      simp only [Slot.mk.injEq]
      exact ⟨lead, pad, item⟩

theorem Reads.pack (h : Reads s ps) : Reads s (pack ps) :=
  ⟨h.1.pack, by rw [spell_pack, h.2]⟩

theorem Reads.unique_layout (a : Reads s ps) (b : Reads s qs) : Parameters.pack ps = Parameters.pack qs :=
  (packed_pack _).unique (packed_pack _) a.pack.1 b.pack.1 (a.pack.2.symm.trans b.pack.2)

/-- No choice made by the recognizer can change even the positions of
the empty slots, let alone the interpreted parameter sequence. -/
theorem Reads.items (a : Reads s ps) (b : Reads s qs) :
    ps.map Slot.item = qs.map Slot.item := by
  rw [← items_pack ps, a.unique_layout b, items_pack]

theorem Reads.entries (a : Reads s ps) (b : Reads s qs) : ps.entries = qs.entries := by
  have e := congrArg (List.filterMap id) (a.items b)
  simpa [Parameters.entries] using e

end Parameters
end Http
