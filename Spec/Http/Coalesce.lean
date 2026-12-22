import Http.Grouping

/-!
# Replacing a group of lines
RFC 9110 §§5.2–5.3, 5.6.1. Distinguish the location of a replacement,
its membership in a declared list grammar and the interpretations that
survive it. A field designer must still select the applicable alternative
if the field admits more than one. No rule resolves competing meanings.
-/

namespace Http

/-- The first occurrence keeps its position and original name. No
unrelated line or byte is changed. Undefined in the absence of a line. -/
inductive Replaces (n value : Octets) : Section → Section → Prop where
  | first : SameName f.name n → Replaces n value (f :: fs)
      ({f with value} :: fs.filter fun g => foldCase g.name != foldCase n)
  | later : ¬ SameName f.name n → Replaces n value fs gs →
      Replaces n value (f :: fs) (f :: gs)

theorem Replaces.selected (h : Replaces n v s t) : Selects n t [v] := by
  induction h with
  | first same =>
    refine .keep same (values_iff.mp ?_)
    rw [values_filter (keep := fun k => k != foldCase n)]
    simp
  | later ne _ ih => exact .skip ne ih

theorem Replaces.other (h : Replaces n v s t) (other : ¬SameName k n) : values k s = values k t := by
  induction h with
  | @first f fs eq =>
    have ne : ¬SameName f.name k := fun e =>
      other ((show foldCase f.name = foldCase k from e).symm.trans eq)
    rw [values_cons, values_cons, values_filter (keep := fun k => k != foldCase n)]
    simp [ne, show foldCase k ≠ foldCase n from other]
  | later _ _ ih => simp only [values_cons, ih]

theorem Replaces.valid (h : Replaces n v s t) (ok : ∀ f ∈ s, f.Valid)
    (value : FieldValue v) : ∀ f ∈ t, f.Valid := by
  induction h with
  | first =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp ok
    exact List.forall_mem_cons.mpr ⟨⟨first.1, value⟩, fun f m => rest f (List.mem_filter.mp m).1⟩
  | later _ _ ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp ok
    exact List.forall_mem_cons.mpr ⟨first, ih rest⟩

theorem ListMerge.repad (h : ListMerge r n d s out members) (choice : Combined n s raw) :
    ListMerge r n d s raw members := by
  obtain ⟨decl, _, sel, _, lines, count⟩ := h
  obtain ⟨_, original, join⟩ := choice
  cases sel.unique original
  exact ⟨decl, _, sel, join, lines, count⟩

/-- Even for a member that admits data commas, reading each line
separately provides the whitespace condition for the original spans. -/
theorem ListMerge.invariant (h : ListMerge r n d s out members)
    (cut : ListRule.Delimited d.member) (budget : Nat) :
    JoinInvariant (ListRule.Receives d.member d.bounds budget) n s := by
  intro _ _ x y _
  rw [(h.repad x).read_iff cut, (h.repad y).read_iff cut]

theorem ListMerge.readings (h : ListMerge r n d s out members)
    (cut : ListRule.Delimited d.member) :
    d.Reads budget n s xs ↔ xs = members := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, joined, read⟩
    exact ((h.repad joined).read_iff cut).mp read
  · rintro rfl
    exact ⟨_, h.preserves budget⟩

/-- Any number of intermediaries may have grouped different adjacent
runs with different padding. The certificate is needed only on the
original lines. This also works for quoted members with data commas. -/
theorem ListMerge.grouped (h : ListMerge r n d s out members)
    (cut : ListRule.Delimited d.member) (groups : Groups (values n s) (values n t)) :
    d.Reads budget n t xs ↔ xs = members :=
  ((h.invariant cut budget).preserves groups xs).symm.trans (h.readings cut)

theorem Replaces.groups (h : Replaces n out s t) (join : Combined n s out) :
    Groups (values n s) (values n t) := by
  obtain ⟨_, sel, joined⟩ := join
  rw [values_iff.mpr sel, values_iff.mpr h.selected]
  simpa using Groups.cons joined Groups.nil

/-- A stable comma-SP profile. Other location and separator choices can
reuse `ListMerge` and `ListAlternative.Reads` independently. -/
def Coalesces (r : ListRegistry) (n : Octets) (d : ListAlternative) (s t : Section)
    (members : List d.Value) : Prop :=
  ∃ out, PreferredMerge r n d s out members ∧ Replaces n out s t

/-- Any two budgets agree here, even zero. The merge introduces no
vacant slot and the result type still distinguishes member spellings
when the chosen member relation does. -/
theorem Coalesces.preserves (h : Coalesces r n d s t members)
    (cut : ListRule.Delimited d.member) (i j : Nat) :
    d.Reads i n s xs ↔ d.Reads j n t xs := by
  obtain ⟨out, ok, replace⟩ := h
  have merge := ok.2.2.1
  have groups := replace.groups (merge.preserves i).1
  rw [merge.readings cut, merge.grouped cut groups]

theorem Coalesces.other (h : Coalesces r n d s t members) (other : ¬SameName k n) :
    values k s = values k t := by
  obtain ⟨_, _, replace⟩ := h
  exact replace.other other

theorem Coalesces.valid (h : Coalesces r n d s t members) (ok : ∀ f ∈ s, f.Valid) :
    ∀ f ∈ t, f.Valid := by
  obtain ⟨_, merge, replace⟩ := h
  exact replace.valid ok merge.valid.2

end Http
