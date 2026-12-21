import Html.Parser.Formatting

/-! Consistency of child edges and parent pointers in the indexed tree.
This invariant allows detached subtrees. Template content fragments have
no ordinary child edge to their owner. Uniqueness and acyclicity are separate
properties. -/
namespace Html.Parser
namespace Arena

def Linked (a : Arena) : Prop :=
  ∀ p i, i ∈ (get a p).children ↔ (get a i).parent = some p

theorem Linked.empty : Linked #[] := by
  intro p i
  simp [get]
  change i ∈ (#[] : Array Idx) ↔ (none : Option Idx) = some p
  simp

theorem get_modify {a : Arena} {i : Idx} (h : i < a.size) (f : Node → Node) (j : Idx) :
    get (modify a i f) j = if i = j then f (get a j) else get a j := by
  by_cases eq : i = j
  · subst j
    simp [get, modify, Array.getElem?_modify, Array.getElem?_eq_getElem h]
  · simp [get, modify, Array.getElem?_modify, eq]

theorem size_detach (a : Arena) (i : Idx) : (detach a i).size = a.size := by
  unfold detach
  split <;> simp [modify]

theorem parent_none (a : Arena) (i : Idx) : (get (detach a i) i).parent = none := by
  by_cases h : i < a.size
  · unfold detach
    split
    · assumption
    · rw [get_modify (by simpa [modify] using h)]
      simp
  · simp [get, Array.getElem?_eq_none (show (detach a i).size ≤ i by simpa [size_detach] using h)]
    rfl

theorem Linked.bounds {a : Arena} (ha : Linked a) {i p : Idx} (edge : (get a i).parent = some p) :
    i < a.size ∧ p < a.size := by
  constructor
  · apply Nat.lt_of_not_ge
    intro h
    simp [get, Array.getElem?_eq_none h] at edge
    contradiction
  · have mem := (ha p i).mpr edge
    apply Nat.lt_of_not_ge
    intro h
    simp [get, Array.getElem?_eq_none h] at mem
    change i ∈ (#[] : Array Idx) at mem
    simp at mem

theorem Linked.detach {a : Arena} (ha : Linked a) (k : Idx) : Linked (Arena.detach a k) := by
  unfold Arena.detach
  split
  · exact ha
  · rename_i q eq
    obtain ⟨hk, hq⟩ := ha.bounds eq
    intro p i
    have h' {f : Node → Node} : k < (modify a q f).size := by simpa [modify] using hk
    simp only [get_modify h', get_modify hq, apply_ite Node.children, apply_ite Node.parent, ite_self]
    by_cases ep : q = p <;> by_cases ei : k = i <;>
      simp [ep, ei, Array.mem_filter, ha p i] <;> grind

theorem mem_insertId (xs : Array Idx) (before : Option Idx) (i k : Idx) :
    i ∈ insertId xs before k ↔ i = k ∨ i ∈ xs := by
  cases before with
  | none => simp [insertId, Array.mem_push, or_comm]
  | some j =>
    unfold insertId
    simp [Array.insertIdxIfInBounds, Array.idxOf_le_size, Array.mem_insertIdx]

theorem Linked.attach {a : Arena} (ha : Linked a) (loc : Place) {k : Idx}
    (hk : k < a.size) (hp : loc.parent < a.size) (free : (get a k).parent = none) :
    Linked (Arena.attach a loc k) := by
  intro p i
  unfold Arena.attach
  have h' {f : Node → Node} : k < (modify a loc.parent f).size := by simpa [modify] using hk
  simp only [get_modify h', get_modify hp, apply_ite Node.children, apply_ite Node.parent, ite_self]
  by_cases ep : loc.parent = p <;> by_cases ei : k = i <;>
    simp [ep, ei, mem_insertId, ha p i] <;> grind

theorem Linked.fresh {a : Arena} (ha : Linked a) (d : Payload) : Linked (a.push {data := d}) := by
  intro p i
  have same (j : Idx) :
      (get (a.push {data := d}) j).children = (get a j).children ∧
      (get (a.push {data := d}) j).parent = (get a j).parent := by
    by_cases h : j = a.size
    · subst j
      simp [get]
      exact ⟨rfl, rfl⟩
    · simp [get, Array.getElem?_push, h]
  rw [(same p).1, (same i).2]
  exact ha p i

theorem Linked.append {a : Arena} (ha : Linked a) (loc : Place) (d : Payload)
    (hp : loc.parent < a.size) : Linked (Arena.append a loc d) :=
  (ha.fresh d).attach loc (by simp)
    (by rw [Array.size_push]; exact Nat.lt_succ_of_lt hp) (by simp [get])

theorem Linked.modify {a : Arena} (ha : Linked a) (k : Idx) (f : Node → Node)
    (cs : ∀ n, (f n).children = n.children) (par : ∀ n, (f n).parent = n.parent) :
    Linked (Arena.modify a k f) := by
  intro p i
  have same (j : Idx) : get (Arena.modify a k f) j =
      match a[j]? with
      | some n => if k = j then f n else n
      | none => default := by
    simp only [get, Arena.modify, Array.getElem?_modify]
    cases a[j]? <;> by_cases h : k = j <;> simp [h]
  have h := ha p i
  rw [same p, same i]
  simp only [get] at h
  cases hp : a[p]? <;> cases hi : a[i]? <;>
    simp_all only [Option.getD_some, Option.getD_none, apply_ite Node.children,
      apply_ite Node.parent, ite_self]

theorem Linked.put {a : Arena} (ha : Linked a) (loc : Place) (c : Char) (hp : loc.parent < a.size) :
    Linked (Arena.put a loc c) := by
  unfold Arena.put
  split
  · exact ha.append _ _ hp
  · split
    · exact ha.modify _ _ (fun _ => rfl) (fun _ => rfl)
    · exact ha.append _ _ hp

/-- Check both directions, including out-of-bounds links on detached nodes. -/
def checkLinks (a : Arena) : Bool :=
  (List.range a.size).all fun j =>
    let n := get a j
    n.children.all (fun i => (get a i).parent == some j) &&
      n.parent.all (fun p => (get a p).children.contains j)

theorem checkLinks_iff (a : Arena) : checkLinks a = true ↔ Linked a := by
  simp only [checkLinks, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Array.all_eq_true_iff_forall_mem, beq_iff_eq, Option.all_eq_true, Array.contains_iff_mem]
  constructor
  · intro h p i
    constructor
    · intro mem
      by_cases hp : p < a.size
      · exact (h p hp).1 i mem
      · simp [get, Array.getElem?_eq_none (Nat.le_of_not_lt hp)] at mem
        change i ∈ (#[] : Array Idx) at mem
        simp at mem
    · intro edge
      by_cases hi : i < a.size
      · exact (h i hi).2 p edge
      · simp [get, Array.getElem?_eq_none (Nat.le_of_not_lt hi)] at edge
        contradiction
  · intro ha j _
    exact ⟨fun i => (ha j i).mp, fun p => (ha p j).mpr⟩

end Arena

theorem Builder.push_linked (b : Builder) (h : Arena.Linked b.arena) (e : Element)
    (hp : b.place.parent < b.arena.size) : Arena.Linked (b.push e).arena := by
  simp only [push]
  have base : Arena.Linked (if b.place.parent == 0 && (Arena.documentElement b.arena).isSome then
      b.arena.push {data := .element e} else Arena.append b.arena b.place (.element e)) := by
    split
    · exact h.fresh _
    · exact h.append _ _ hp
  split
  · exact (base.fresh .fragment).modify _ _ (fun _ => rfl) (fun _ => rfl)
  · exact base

theorem Builder.move_linked (b : Builder) (h : Arena.Linked b.arena) (i : Idx) (loc : Place)
    (hi : i < b.arena.size) (hp : loc.parent < b.arena.size) :
    Arena.Linked (b.move i loc).arena :=
  (h.detach i).attach loc (by simpa [Arena.size_detach]) (by simpa [Arena.size_detach])
    (Arena.parent_none ..)

end Html.Parser
