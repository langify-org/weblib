import Http.Combination

/-!
# Repeated combination and separator whitespace
RFC 9110 §§5.2–5.3, 5.6.1. At an actual separator, OWS choices cannot
change the number or locations of empty slots. For a language without
data commas, every comma is such a separator. A grammar which allows
commas inside a member needs other evidence, e.g. `ListMerge`.
-/

namespace Http
open ListRule

private theorem cut_comma {stem rest a b : Octets} (free : 44 ∉ stem)
    (cut : stem ++ rest = a ++ 44 :: b) : ∃ more, a = stem ++ more ∧ rest = more ++ 44 :: b := by
  rcases List.append_eq_append_iff.mp cut with h | ⟨_ | ⟨c, cs⟩, left, right⟩
  · exact h
  · exact ⟨[], by simpa using left.symm, right.symm⟩
  · cases (List.cons.inj right).1
    exact (free (left.symm ▸ List.mem_append_right a List.mem_cons_self)).elim

private theorem ows_free (h : OWS s) : 44 ∉ s := fun m => (by decide : ¬wsp 44) (h _ m)

private theorem adjust {p : Octets → α → Prop}
    (starts : ∀ {x a}, Member p x a → Stops wsp x)
    (free : ∀ {x a}, Member p x a → 44 ∉ x)
    (h : Separated (Optional p) raw parts)
    (cut : raw = pre ++ 44 :: old) (tail : old.dropWhile wsp = new.dropWhile wsp) :
    Separated (Optional p) (pre ++ 44 :: new) parts := by
  have safe {x a} (m : Optional p x a) : 44 ∉ x := by
    cases a with
    | none => simp [show x = [] from m]
    | some => exact free m
  induction h generalizing pre with
  | last m => exact (safe m (by rw [cut]; simp)).elim
  | @more x a l r y as m hl hr rest ih =>
    have no : 44 ∉ x ++ l := by simp [safe m, ows_free hl]
    obtain ⟨_ | ⟨c, cs⟩, rfl, eq⟩ := cut_comma no cut
    · rw [List.append_nil]
      rw [← (List.cons.inj eq).2, List.dropWhile_append_of_pos hr] at tail
      have next := rest.drop_ows starts
      rw [tail] at next
      have join := Separated.more m hl
        (show OWS (new.takeWhile wsp) from List.all_eq_true.mp List.all_takeWhile) next
      rwa [List.takeWhile_append_dropWhile] at join
    · obtain ⟨rfl, more⟩ := List.cons.inj eq
      obtain ⟨mid, rfl, sub⟩ := cut_comma (ows_free hr) more
      simpa using Separated.more m hl hr (ih sub)

theorem Joined.repad {p : Octets → α → Prop}
    (left : Joined vs s) (right : Joined vs t)
    (starts : ∀ {x a}, Member p x a → Stops wsp x)
    (free : ∀ {x a}, Member p x a → 44 ∉ x)
    (h : Separated (Optional p) (pre ++ s) parts) :
    Separated (Optional p) (pre ++ t) parts := by
  induction left generalizing pre t with
  | one => cases right; exact h
  | @more pad y ys rest x old _ ih =>
    cases right with
    | @more new _ _ suffix _ next rest' =>
      have equal : (pad ++ rest).dropWhile wsp = (new ++ rest).dropWhile wsp := by
        rw [List.dropWhile_append_of_pos old, List.dropWhile_append_of_pos next]
      have step := adjust starts free h (pre := pre ++ x) (by simp) equal
      have k := ih (pre := (pre ++ x) ++ 44 :: new) rest' (by simpa using step)
      simpa using k

/-- At a fixed vacancy budget this also preserves rejection. In particular
a sender using the comma-SP convention cannot mask an over-budget line. -/
theorem Joined.receive_iff {p : Octets → α → Prop}
    (left : Joined vs s) (right : Joined vs t)
    (starts : ∀ {x a}, Member p x a → Stops wsp x)
    (free : ∀ {x a}, Member p x a → 44 ∉ x) :
    Receives p b budget s xs ↔ Receives p b budget t xs := by
  apply and_congr_right
  intro _
  refine exists_congr fun parts => and_congr_left fun _ =>
    ⟨left.repad (pre := []) right starts free, right.repad (pre := []) left starts free⟩

theorem ListRule.token_free (h : Member TokenMember x a) : 44 ∉ x :=
  fun m => (by decide : ¬tchar 44) (h.2.1.2 _ m)

/-- A proxy may group consecutive occurrences in a name's projection.
This position constraint alone does not establish preservation of meaning. -/
inductive Groups : List Octets → List Octets → Prop where
  | nil : Groups [] []
  | cons : Joined chunk value → Groups rest out → Groups (chunk ++ rest) (value :: out)

theorem Groups.refl (vs : List Octets) : Groups vs vs := by
  induction vs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons .one ih

theorem Joined.append (a : Joined xs x) (b : Joined ys y) (p : OWS pad) :
    Joined (xs ++ ys) (x ++ 44 :: (pad ++ y)) := by
  induction a with
  | one =>
    obtain ⟨_, _, rfl⟩ := List.exists_cons_of_ne_nil b.nonempty
    exact .more p b
  | more ws _ ih => simpa using Joined.more ws ih

/-- A second round of combination cannot introduce a permutation. -/
theorem Groups.flatten (g : Groups vs us) (h : Joined us s) : Joined vs s := by
  induction g generalizing s with
  | nil => cases h
  | cons joined rest ih =>
    cases h with
    | one => cases rest; simpa
    | more ws tail => exact joined.append (ih tail) ws

private theorem Groups.split (h : Groups xs (ys ++ zs)) :
    ∃ us vs, xs = us ++ vs ∧ Groups us ys ∧ Groups vs zs := by
  induction ys generalizing xs with
  | nil => exact ⟨[], _, rfl, .nil, h⟩
  | cons y ys ih =>
    cases h with
    | cons j rest =>
      obtain ⟨a, b, rfl, ga, gb⟩ := ih rest
      exact ⟨_, _, (List.append_assoc ..).symm, .cons j ga, gb⟩

/-- Order preservation composes across proxies, even if successive hops
choose different group boundaries and whitespace. -/
theorem Groups.trans (a : Groups xs ys) (b : Groups ys zs) : Groups xs zs := by
  induction b generalizing xs with
  | nil => cases a; exact .nil
  | cons joined _ ih =>
    obtain ⟨_, _, rfl, first, tail⟩ := a.split
    exact .cons (first.flatten joined) (ih tail)

theorem Groups.nonempty (h : Groups xs ys) (ne : xs ≠ []) : ys ≠ [] := by
  cases h with
  | nil => contradiction
  | cons => simp

/-- A field definition can relate the combined octets to any type
of result, including a sum of competing interpretations. Include
every spelling of the separator allowed in §§5.2–5.3. -/
def ReadsCombined (p : Octets → α → Prop) (n : Octets) (s : Section) (a : α) : Prop :=
  ∃ raw, Combined n s raw ∧ p raw a

/-- The inserted OWS must be immaterial to this interpretation.
This is a property of the original spans, prior to any regrouping. -/
def JoinInvariant (p : Octets → α → Prop) (n : Octets) (s : Section) : Prop :=
  ∀ ⦃x y⦄, Combined n s x → Combined n s y → ∀ a, p x a ↔ p y a

/-- Abstract regrouping can only remove readings, by committing to
particular separators. No property of the field grammar is needed. -/
theorem Groups.pullback (g : Groups (values n s) (values n t)) (h : ReadsCombined p n t a) :
    ReadsCombined p n s a := by
  obtain ⟨_, ⟨_, sel, join⟩, read⟩ := h
  rw [← values_iff.mpr sel] at join
  exact ⟨_, ⟨_, values_select _ _, g.flatten join⟩, read⟩

theorem JoinInvariant.preserves {p : Octets → α → Prop} (h : JoinInvariant p n s)
    (g : Groups (values n s) (values n t)) (a : α) :
    ReadsCombined p n s a ↔ ReadsCombined p n t a := by
  refine ⟨?_, g.pullback⟩
  rintro ⟨raw, original, value⟩
  have ne : values n s ≠ [] := by
    obtain ⟨_, sel, join⟩ := original
    rw [values_iff.mpr sel]
    exact join.nonempty
  have pad : CommaSP (values n t) (List.intercalate [44, 32] (values n t)) :=
    ⟨g.nonempty ne, rfl⟩
  exact ⟨_, ⟨_, values_select _ _, pad.joined⟩,
    (h original ⟨_, values_select _ _, g.flatten pad.joined⟩ a).mp value⟩

/-- Exact criterion for *all* abstract regroupings. In the converse
direction it suffices to test the regroupings into a single occurrence.
Actual transmission also needs field validity and permission to merge. -/
theorem joinInvariant_iff :
    JoinInvariant p n s ↔ ∀ t, Groups (values n s) (values n t) →
      ∀ a, ReadsCombined p n s a ↔ ReadsCombined p n t a := by
  refine ⟨fun h _ => h.preserves, fun all => ?_⟩
  have single {x} (h : Combined n s x) (a) : ReadsCombined p n s a ↔ p x a := by
    obtain ⟨_, sel, join⟩ := h
    have one : Selects n [⟨n, x⟩] [x] := .keep rfl .nil
    have group : Groups (values n s) (values n [⟨n, x⟩]) := by
      rw [values_iff.mpr sel, values_iff.mpr one]
      simpa using Groups.cons join Groups.nil
    rw [all _ group]
    simp [ReadsCombined, Combined.single one]
  exact fun _ _ x y a => (single x a).symm.trans (single y a)

/-- For a chosen list alternative every complete reading is one
instance of `ReadsCombined`. -/
def ListAlternative.Reads (d : ListAlternative) (budget : Nat) (n : Octets) (s : Section)
    (xs : List d.Value) : Prop :=
  ReadsCombined (Receives d.member d.bounds budget) n s xs

/-- For a grammar without data commas, a recipient can choose comma-SP
before looking for members. The converse includes errors and finite
vacancy budgets on untrusted input. -/
theorem combined_receives_iff {p : Octets → α → Prop}
    (starts : ∀ {x a}, Member p x a → Stops wsp x)
    (free : ∀ {x a}, Member p x a → 44 ∉ x) :
    (∃ raw, Combined n s raw ∧ Receives p b budget raw xs) ↔
      ∃ raw, CommaSP (values n s) raw ∧ Receives p b budget raw xs := by
  constructor
  · rintro ⟨_, ⟨vs, sel, join⟩, read⟩
    rw [values_iff.mpr sel]
    have pad : CommaSP vs (List.intercalate [44, 32] vs) := ⟨join.nonempty, rfl⟩
    exact ⟨_, pad, (join.receive_iff pad.joined starts free).mp read⟩
  · rintro ⟨_, pad, read⟩
    exact ⟨_, ⟨_, values_select _ _, pad.joined⟩, read⟩

/-- Grouping alone does not generally preserve a field's meaning. But
for comma-free members with no leading OWS, it preserves *every*
reading under a given budget, even for lines with empty slots. -/
theorem Groups.read_iff (d : ListAlternative) {xs : List d.Value}
    (h : Groups (values n s) (values n t))
    (starts : ∀ {x a}, Member d.member x a → Stops wsp x)
    (free : ∀ {x a}, Member d.member x a → 44 ∉ x) :
    d.Reads budget n s xs ↔ d.Reads budget n t xs := by
  refine JoinInvariant.preserves (p := Receives d.member d.bounds budget) ?_ h xs
  rintro _ _ ⟨_, sel, left⟩ ⟨_, sel', right⟩ _
  cases sel.unique sel'
  exact left.receive_iff right starts free

end Http
