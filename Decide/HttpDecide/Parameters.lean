import Http.Layout
import HttpDecide.Lexical
import HttpDecide.Quoted

/-!
# Parameter scanner
RFC 9110 §5.6.6. Each successful step consumes one semicolon,
retains the maximal OWS spans and does not search inside quoted data
for separators. Termination follows from strict suffix consumption.
-/

namespace Http

private def scanValue (s : Octets) : Option (ParameterValue × Octets) :=
  if s.head? = some 34 then
    (Quoted.scan s).map fun (q, rest) => (.quoted q, rest)
  else
    (scanToken s).map fun (t, rest) => (.token t, rest)

private theorem value_sound {v : ParameterValue} (h : scanValue s = some (v, rest)) :
    v.Valid ∧ s = v.spell ++ rest := by
  rw [scanValue] at h
  split at h
  · obtain ⟨⟨q, t⟩, read, eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    exact Quoted.scan_iff.mp read
  · obtain ⟨⟨token, t⟩, read, eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    obtain ⟨ok, _, e⟩ := scanToken_iff.mp read
    exact ⟨ok, e⟩

private theorem value_complete {v : ParameterValue} (h : v.Valid) (stop : Stops tchar rest) :
    scanValue (v.spell ++ rest) = some (v, rest) := by
  cases v with
  | token t =>
    have ok : Token t := h
    have ne : (t ++ rest).head? ≠ some 34 := by
      intro bad
      obtain ⟨tail, eq⟩ := List.head?_eq_some_iff.mp bad
      exact ok.not_start (b := 34) (by decide) eq
    rw [ParameterValue.spell, scanValue, ite_eq_right ne, scanToken_iff.mpr ⟨ok, stop, rfl⟩]
    rfl
  | quoted q =>
    have mark : (q.spell ++ rest).head? = some 34 := rfl
    rw [ParameterValue.spell, scanValue, ite_eq_left mark, Quoted.scan_iff.mpr ⟨h, rfl⟩]
    rfl

/-- Read the parameter at the beginning of a longer production. -/
def Parameter.scan (s : Octets) : Option (Parameter × Octets) := do
  let (name, tail) ← tokenBefore 61 s
  let (v, rest) ← scanValue tail
  return (⟨name, v⟩, rest)

theorem Parameter.scan_sound {p : Parameter} (h : scan s = some (p, rest)) :
    p.Valid ∧ s = p.spell ++ rest := by
  simp [scan, Option.bind_eq_some_iff, tokenBefore_iff (d := 61) (by decide)] at h
  obtain ⟨a, b, ⟨key, rfl⟩, v, hv, rfl⟩ := h
  obtain ⟨ok, eq⟩ := value_sound hv
  exact ⟨⟨key, ok⟩, by simp [spell, eq]⟩

theorem Parameter.scan_complete {p : Parameter} (h : p.Valid) (stop : Stops tchar rest) :
    scan (p.spell ++ rest) = some (p, rest) := by
  obtain ⟨k, v⟩ := p
  have first := (tokenBefore_iff (d := 61) (rest := v.spell ++ rest) (by decide)).mpr
    ⟨h.1, rfl⟩
  simp [scan, spell, first, value_complete h.2 stop]

namespace Parameters

private def scanItem (s : Octets) : Option (Option Parameter × Octets) :=
  if s = [] ∨ s.head? = some 59 then some (none, s)
  else (Parameter.scan s).map fun (p, rest) => (some p, rest)

private theorem item_sound (h : scanItem s = some (item, rest)) :
    (∀ p, item = some p → p.Valid) ∧ s = item.toList.flatMap Parameter.spell ++ rest ∧
      (item = none → Stops wsp rest) := by
  rw [scanItem] at h
  split at h
  · rename_i empty
    cases h
    refine ⟨by simp, rfl, fun _ => ?_⟩
    rcases empty with rfl | eq
    · exact .nil
    · obtain ⟨_, rfl⟩ := List.head?_eq_some_iff.mp eq
      exact .cons (by decide)
  · obtain ⟨⟨p, r⟩, read, eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    obtain ⟨ok, wire⟩ := Parameter.scan_sound read
    simp [ok, wire]

private theorem item_complete {a : Slot} (ok : a.Valid) (good : Valid as)
    (aligned : Packed (a :: as)) : scanItem (suffix a.item as) = some (a.item, as.spell) := by
  cases e : a.item with
  | none =>
    rw [suffix, scanItem]
    rcases start (aligned.1 e) with empty | ⟨t, next⟩
    · simp [empty]
    · simp [next]
  | some p =>
    have hp := ok.2.2 _ e
    rw [suffix, scanItem, ite_eq_right, Parameter.scan_complete hp good.stops]
    · rfl
    · rw [Parameter.spell, List.append_assoc]
      rintro (empty | semi)
      · exact hp.1.1 (List.append_eq_nil_iff.mp empty).1
      · obtain ⟨_, eq⟩ := List.head?_eq_some_iff.mp semi
        exact hp.1.not_start (b := 59) (by decide) eq

private def slot (s : Octets) : Option (Slot × Octets) :=
  match s.dropWhile wsp with
  | [] => none
  | b :: bs =>
    if b = 59 then
      (scanItem (bs.dropWhile wsp)).map fun (item, rest) =>
        (⟨s.takeWhile wsp, bs.takeWhile wsp, item⟩, rest)
    else none

private theorem slot_sound (h : slot s = some (a, rest)) :
    a.Valid ∧ s = a.spell ++ rest ∧ (a.item = none → Stops wsp rest) := by
  have cut := List.takeWhile_append_dropWhile (p := wsp) (l := s)
  unfold slot at h
  split at h
  · contradiction
  · rename_i b bs eq
    split at h
    · subst b
      rw [eq] at cut
      obtain ⟨⟨item, r⟩, read, e⟩ := Option.map_eq_some_iff.mp h
      cases e
      obtain ⟨ok, tail, stop⟩ := item_sound read
      refine ⟨⟨List.all_eq_true.mp List.all_takeWhile, List.all_eq_true.mp List.all_takeWhile, ok⟩,
        ?_, stop⟩
      simp only [Slot.spell, List.append_assoc, List.cons_append, ← tail,
        List.takeWhile_append_dropWhile, cut]
    · contradiction

private theorem slot_complete (ok : Valid (a :: as)) (packed : Packed (a :: as)) :
    slot (spell (a :: as)) = some (a, spell as) := by
  obtain ⟨ha, hs⟩ := List.forall_mem_cons.mp ok
  have semi (x) : Stops wsp (59 :: x) := .cons (by decide)
  obtain ⟨x, y⟩ := (semi (a.after ++ suffix a.item as)).split ha.1
  obtain ⟨z, w⟩ := (packed.after ha).split ha.2.1
  rw [slot, unfold_slot, y]
  simp only [ite_true, x, z, w, item_complete ha hs packed]
  rfl

private def loop (s : Octets) (acc : Parameters) : Option Parameters :=
  if s.isEmpty then some acc.reverse
  else match _h : slot s with
    | none => none
    | some (a, rest) => loop rest (a :: acc)
termination_by s.length
decreasing_by
  rw [(slot_sound _h).2.1]
  simp [Slot.spell]
  omega

private theorem noLeading (h : Valid as) (stop : Stops wsp (spell as)) : leading as = [] := by
  cases as with
  | nil => rfl
  | cons a as =>
    have pad := (h _ List.mem_cons_self).1
    rw [unfold_slot] at stop
    rw [leading]
    cases e : a.before with
    | nil => rfl
    | cons b bs =>
      rw [e] at stop pad
      exact Bool.false_ne_true ((stop b rfl).symm.trans (pad b List.mem_cons_self)) |>.elim

private theorem loop_sound (h : loop s acc = some result) :
    ∃ ps, Reads s ps ∧ Packed ps ∧ result = acc.reverse ++ ps := by
  induction s, acc using loop.induct with
  | case1 s acc empty =>
    rw [loop, ite_eq_left empty] at h
    cases h
    exact ⟨[], ⟨by simp [Valid], by simpa [spell] using empty⟩, trivial, by simp⟩
  | case2 s acc ne bad =>
    rw [loop, ite_eq_right ne] at h
    split at h <;> grind
  | case3 s acc ne a rest step ih =>
    obtain ⟨ok, eq, stop⟩ := slot_sound step
    rw [loop, ite_eq_right ne] at h
    replace h : loop rest (a :: acc) = some result := by split at h <;> grind
    obtain ⟨ps, ⟨valid, rfl⟩, packed, out⟩ := ih h
    exact ⟨a :: ps, ⟨List.forall_mem_cons.mpr ⟨ok, valid⟩, eq⟩,
      ⟨fun empty => noLeading valid (stop empty), packed⟩, by simpa using out⟩

private theorem loop_complete (h : Valid ps) (aligned : Packed ps) (acc : Parameters) :
    loop ps.spell acc = some (acc.reverse ++ ps) := by
  induction ps generalizing acc with
  | nil => rw [loop]; simp [spell]
  | cons a as ih =>
    have ne : ¬(spell (a :: as)).isEmpty := by simp [spell, Slot.spell]
    rw [loop, ite_eq_right ne]
    have step := slot_complete h aligned
    have done := ih (List.forall_mem_cons.mp h).2 aligned.2 (a :: acc)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at done
    split <;> grind

/-- A left-to-right scan, assigning shared padding to the earlier slot. -/
def parse (s : Octets) : Option Parameters := loop s []

theorem parse_iff : parse s = some ps ↔ Reads s ps ∧ Packed ps := by
  constructor
  · intro h
    obtain ⟨q, ok, packed, rfl⟩ := loop_sound h
    exact ⟨ok, packed⟩
  · rintro ⟨⟨ok, rfl⟩, packed⟩
    exact loop_complete ok packed []

/-- Completeness for *every* grammatical derivation, including the ones
that attribute part of an OWS span to the next semicolon. -/
theorem parse_reading (h : Reads s ps) : parse s = some (pack ps) :=
  parse_iff.mpr ⟨h.pack, packed_pack _⟩

theorem accepted_iff : (parse s).isSome ↔ Syntax "parameters" s := by
  rw [syntax_iff, Option.isSome_iff_exists]
  exact ⟨fun ⟨ps, h⟩ => ⟨ps, (parse_iff.mp h).1⟩, fun ⟨_, h⟩ => ⟨_, parse_reading h⟩⟩

end Parameters
end Http
