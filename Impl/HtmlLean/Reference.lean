import Html.Reference
import Html.EntityTable

namespace HtmlLean.Reference
open Html Html.Reference

/-- No ordering or prefix-free assumption on the table. -/
def longest (input : List Char) : List Entry → Option Entry
  | [] => none
  | e :: es =>
    let prev := longest input es
    if e.1.toList.isPrefixOf input then
      match prev with
      | none => some e
      | some p => if p.1.toList.length ≤ e.1.toList.length then some e else some p
    else prev

theorem longest_correct (input : List Char) (table : List Entry) :
    Longest table input (longest input table) := by
  induction table with
  | nil => simp [longest, Longest]
  | cons e es ih =>
    rw [longest]
    cases he : longest input es with
    | none =>
      rw [he] at ih
      simp only [List.isPrefixOf_iff_prefix]
      split <;> simp_all [Longest] <;> grind
    | some p =>
      rw [he] at ih
      simp only [List.isPrefixOf_iff_prefix]
      split
      · split <;> simp_all [Longest] <;> grind
      · simp_all [Longest]; grind

/-- The sentinel is the first value outside the Unicode range. Once reached,
further digits cannot change the kind of error. -/
def bound := 0x110000

def accumulate (b : Radix) (n : Nat) (ds : List Char) : Nat :=
  ds.foldl (fun k c => min bound (k * b.base + (digit b c).getD 0)) n

theorem accumulate_eq {b n ds m} (h : Digits b n ds m) :
    accumulate b (min bound n) ds = min bound m := by
  induction h with
  | nil => rfl
  | @cons c d n cs m hd _ ih =>
    simp only [accumulate, List.foldl_cons, hd, Option.getD_some]
    have clamp : min bound (min bound n * b.base + d) = min bound (n * b.base + d) := by
      cases b <;> simp only [Radix.base] <;> omega
    rw [clamp]
    exact ih

theorem bound_preserves (n : Nat) :
    fault (min bound n) = fault n ∧ emit (min bound n) = emit n := by
  by_cases h : n ≤ bound
  · simp [Nat.min_eq_right h]
  · have h₁ : 0x10ffff < n := by unfold bound at h; omega
    have h₂ : n ≠ 0 := by omega
    rw [Nat.min_eq_left (by omega : bound ≤ n)]
    simp [emit, fault, bound, h₁, h₂]

def numeric (b : Radix) (marker ds : List Char) : Result :=
  let digits := ds.takeWhile fun c => (digit b c).isSome
  if digits.isEmpty then ⟨marker.length, '&' :: marker, [.noDigits]⟩
  else
    let n := accumulate b 0 digits
    let terminated := (ds.drop digits.length).head? == some ';'
    ⟨marker.length + digits.length + (if terminated then 1 else 0), [emit n],
     (if terminated then [] else [.missingSemicolon]) ++ (fault n).toList⟩

def named (attr : Bool) (cs : List Char) : Result :=
  match longest cs Entities.table with
  | none =>
    let ns := cs.takeWhile Char.isAlphanum
    let unknown := !ns.isEmpty && (cs.drop ns.length).head? == some ';'
    ⟨ns.length, '&' :: ns, if unknown then [.unknownName] else []⟩
  | some (k, v) =>
    let ns := k.toList
    let legacy := ns.getLast? != some ';'
    let blocked := (cs.drop ns.length).head?.any fun c => c == '=' || c.isAlphanum
    if attr && legacy && blocked then ⟨ns.length, '&' :: ns, []⟩
    else ⟨ns.length, v, if legacy then [.missingSemicolon] else []⟩

/-- Input starts after the ampersand. A blocked legacy name in an attribute
stays literal. Error positions are at the first unconsumed character. -/
def read (attr : Bool) : List Char → Result
  | '#' :: 'x' :: cs => numeric .hex ['#', 'x'] cs
  | '#' :: 'X' :: cs => numeric .hex ['#', 'X'] cs
  | '#' :: cs => numeric .decimal ['#'] cs
  | cs => if cs.head?.any Char.isAlphanum then named attr cs else ⟨0, ['&'], []⟩

theorem digits_split {b n ds m} (h : Digits b n ds m) (rest : List Char) :
    (ds ++ ';' :: rest).takeWhile (fun c => (digit b c).isSome) = ds := by
  induction h with
  | nil => cases b <;> rfl
  | cons hd _ ih => simp [hd, ih]

theorem numeric_correct {b ds n} (h : Digits b 0 ds n) (ne : ds ≠ [])
    (allowed : Allowed n) (marker rest : List Char) :
    numeric b marker (ds ++ ';' :: rest) =
      ⟨marker.length + ds.length + 1, [Char.ofNat n], []⟩ := by
  have acc : accumulate b 0 ds = n := by
    have hle : n ≤ bound := by unfold bound; exact Nat.le_trans allowed.1 (by decide)
    simpa [Nat.min_eq_right hle] using accumulate_eq h
  simp [numeric, digits_split h, ne, acc, emit, (fault_none_iff n).mpr allowed]

/-- The source table is checked separately. A terminated key cannot be a
proper prefix of another key, and its expansion is unambiguous. -/
def TableLaw (table : List Entry) : Prop :=
  ∀ e ∈ table, e.1.toList.getLast? = some ';' →
    ∀ f ∈ table, e.1.toList <+: f.1.toList → e = f

private theorem certificate {xs : List Entry} (ok : Entities.check xs = true) :
    (∀ e ∈ xs, e.1.toList.head?.any Char.isAlphanum = true ∧
      ∀ c ∈ e.1.toList.dropLast, c.isAlphanum = true) ∧
    xs.Pairwise (fun a b => a.1 < b.1) := by
  induction xs with
  | nil => simp
  | cons e es ih =>
    rw [Entities.check] at ok
    simp only [Bool.and_eq_true, List.all_eq_true] at ok
    obtain ⟨shape, ordered⟩ := ih ok.2
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_, ordered⟩⟩
    · simpa [shape] using And.intro ok.1.1 shape
    · intro f mem
      cases es with
      | nil => contradiction
      | cons g gs =>
        have lt : e.1 < g.1 := by simpa using ok.1.2
        rcases List.mem_cons.mp mem with rfl | h
        · exact lt
        · exact Trans.trans lt ((List.pairwise_cons.mp ordered).1 f h)

private theorem uniqueKey {xs : List Entry} (h : xs.Pairwise (fun a b => a.1 < b.1))
    {e f : Entry} (he : e ∈ xs) (hf : f ∈ xs) (eq : e.1 = f.1) : e = f := by
  induction xs with
  | nil => contradiction
  | cons a as ih =>
    obtain ⟨lt, tail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp he with rfl | hx
    · rcases List.mem_cons.mp hf with rfl | hy
      · rfl
      · have hlt := lt f hy
        rw [eq] at hlt
        exact (Std.lt_irrefl hlt).elim
    · rcases List.mem_cons.mp hf with rfl | hy
      · have hlt := lt e hx
        rw [eq] at hlt
        exact (Std.lt_irrefl hlt).elim
      · exact ih tail hx hy

theorem tableLaw : TableLaw Entities.table := by
  intro e he last f hf pref
  obtain ⟨shape, ordered⟩ := certificate Entities.checked
  apply uniqueKey ordered he hf
  apply String.toList_inj.mp
  obtain ⟨rest, hr⟩ := pref
  by_cases h : rest = []
  · simpa [h] using hr
  · have hmem : ';' ∈ f.1.toList.dropLast := by
      rw [← hr, List.dropLast_append_of_ne_nil h]
      exact List.mem_append_left _ (List.mem_of_getLast? last)
    have bad := (shape _ hf).2 _ hmem
    exact absurd bad (by decide : ¬ ';'.isAlphanum = true)

theorem longest_terminated {table : List Entry} (ok : TableLaw table)
    {e : Entry} (mem : e ∈ table) (term : e.1.toList.getLast? = some ';') (rest : List Char) :
    longest (e.1.toList ++ rest) table = some e := by
  have h := longest_correct (e.1.toList ++ rest) table
  cases hx : longest (e.1.toList ++ rest) table with
  | none => rw [hx] at h; exact (h e mem (List.prefix_append _ _)).elim
  | some f =>
    rw [hx] at h
    have le := h.2.2 e mem (List.prefix_append _ _)
    have hp := List.prefix_iff_eq_take.mp h.2.1
    have pref : e.1.toList <+: f.1.toList := by
      apply List.prefix_iff_eq_take.mpr
      conv => rhs; arg 2; rw [hp]
      rw [List.take_take, Nat.min_eq_left le, List.take_left]
    rw [ok e mem term f h.1 pref]

theorem named_terminated {k v}
    (mem : (k, v) ∈ Entities.table) (term : k.toList.getLast? = some ';')
    (attr : Bool) (rest : List Char) :
    named attr (k.toList ++ rest) = ⟨k.toList.length, v, []⟩ := by
  have h := longest_terminated tableLaw mem term rest
  simp [named, h, term]

/-- All three author forms decode without an error in both text and attributes.
No restriction on the suffix is needed, even for adjacent references. -/
theorem read_correct {src chars} (h : Denotes src chars) (attr : Bool) (rest : List Char) :
    read attr (src.tail ++ rest) = ⟨src.tail.length, chars, []⟩ := by
  cases h with
  | @named k v mem term =>
    have head : k.toList.head?.any Char.isAlphanum = true :=
      ((certificate Entities.checked).1 _ mem).1
    have eq := named_terminated mem term attr rest
    simp only [List.tail_cons]
    cases hk : k.toList with
    | nil => simp [hk] at head
    | cons c cs =>
      rw [hk] at eq head
      have hn : c ≠ '#' := by intro e; subst c; exact absurd head (by decide : ¬ '#'.isAlphanum = true)
      simp only [List.cons_append] at eq ⊢
      simp only [List.head?_cons, Option.any_some] at head
      rw [read, List.head?_cons, Option.any_some, ite_eq_left head]
      · exact eq
      all_goals simp [hn]
  | @decimal ds n ne dsval allowed =>
    have eq := numeric_correct dsval ne allowed ['#'] rest
    cases dsval with
    | nil => contradiction
    | @cons c d _ cs _ hd _ =>
      have hx : c ≠ 'x' := by intro e; subst c; cases hd
      have hX : c ≠ 'X' := by intro e; subst c; cases hd
      simp only [List.cons_append, List.nil_append, List.tail_cons, List.append_assoc] at eq ⊢
      rw [read]
      · simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using eq
      all_goals simp [hx, hX]
  | @hex x ds n hx ne dsval allowed =>
    have eq := numeric_correct dsval ne allowed ['#', x] rest
    simp at hx
    rcases hx with rfl | rfl <;>
      simp only [List.cons_append, List.nil_append, List.tail_cons, List.append_assoc, read] <;>
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using eq

theorem denotes_unique {src v w} (hv : Denotes src v) (hw : Denotes src w) : v = w := by
  have eq := (read_correct hv false []).symm.trans (read_correct hw false [])
  exact congrArg Result.chars eq

end HtmlLean.Reference
