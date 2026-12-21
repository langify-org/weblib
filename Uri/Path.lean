/-! RFC 3986 §§5.2.3–5.2.4. Work on whole, still-escaped path segments.
The empty segment matters both at the root and between consecutive slashes. -/
namespace Uri.Path

def segments (path : String) : List String := (path.toList.splitOn '/').map String.ofList

def join (xs : List String) : String := "/".intercalate xs

theorem join_segments (path : String) : join (segments path) = path := by
  apply String.toList_injective
  simp only [join, segments, String.toList_intercalate, List.map_map, Function.comp_def,
    String.toList_ofList]
  change ['/'].intercalate (List.map id (path.toList.splitOn '/')) = _
  rw [List.map_id]
  exact List.intercalate_splitOn '/'

/-- A base with an authority and an empty path contributes a leading slash. -/
def merge (hasAuthority : Bool) (base path : String) : String :=
  if hasAuthority && base.isEmpty then "/" ++ path
  else join ((segments base).dropLast ++ segments path)

private def dot (s : String) := s == "." || s == ".."

-- The stack is reversed. After cancelling the first segment of a
-- rootless path, the next slash still belongs to the input.
private def pop : List String → List String
  | _ :: y :: ys => y :: ys
  | _ => [""]

private def scan (stack : List String) : List String → List String
  | [] => stack.reverse
  | x :: xs =>
    if dot x then
      if stack.isEmpty then scan [] xs
      else
        let next := if x == ".." then pop stack else stack
        if xs.isEmpty then ("" :: next).reverse else scan next xs
    else scan (x :: stack) xs

def removeDots (path : String) := join (scan [] (segments path))

def Normal (path : String) : Prop := ∀ x ∈ segments path, dot x = false

private theorem separated (path : String) : ∀ x ∈ segments path, '/' ∉ x.toList := by
  suffices ∀ cs : List Char, ∀ xs ∈ cs.splitOn '/', '/' ∉ xs by
    simpa [segments] using this path.toList
  intro cs
  induction cs with
  | nil => simp
  | cons x cs ih =>
    rw [List.splitOn_cons_eq_ite_modifyHead]
    split
    · simpa using ih
    · rename_i ne
      cases h : cs.splitOn '/' with
      | nil => simp
      | cons y ys =>
        rw [h] at ih
        simp only [List.forall_mem_cons] at ih
        simpa [ne, (show '/' ≠ x from Ne.symm (by simpa using ne))] using ih

private def Clean (x : String) : Prop := dot x = false ∧ '/' ∉ x.toList

private theorem pop_clean (h : ∀ x ∈ stack, Clean x) : ∀ x ∈ pop stack, Clean x := by
  cases stack with
  | nil => exact by simp [pop, Clean, dot]
  | cons x xs =>
    cases xs with
    | nil => exact by simp [pop, Clean, dot]
    | cons y ys => exact fun z hz => h z (List.mem_cons_of_mem x hz)

private theorem clean (h : ∀ x ∈ xs, '/' ∉ x.toList) (p : ∀ x ∈ stack, Clean x) :
    ∀ x ∈ scan stack xs, Clean x := by
  induction xs generalizing stack with
  | nil => simpa [scan] using p
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    rw [scan]
    split
    · split
      · exact ih b (by simp)
      · have q : ∀ y ∈ (if x == ".." then pop stack else stack), Clean y := by
          split
          · exact pop_clean p
          · exact p
        dsimp only
        split
        · simp only [List.mem_reverse, List.forall_mem_cons]
          exact ⟨by simp [Clean, dot], q⟩
        · exact ih b q
    · rename_i ne
      exact ih b (List.forall_mem_cons.mpr ⟨⟨Bool.eq_false_iff.mpr ne, a⟩, p⟩)

theorem normal (path : String) : Normal (removeDots path) := by
  have ok := clean (separated path) (stack := []) (by simp)
  unfold Normal removeDots
  generalize scan [] (segments path) = xs at *
  have h := String.toList_split_intercalate (c := '/') (l := xs) (fun x m => (ok x m).2)
  rw [String.toList_split_char] at h
  change segments (join xs) = _ at h
  rw [h]
  split
  · simp [dot]
  · exact fun x m => (ok x m).1

theorem Normal.fixed (h : Normal path) : removeDots path = path := by
  have pass (xs stack : List String) (ok : ∀ x ∈ xs, dot x = false) :
      scan stack xs = stack.reverse ++ xs := by
    induction xs generalizing stack with
    | nil => simp [scan]
    | cons x xs ih =>
      obtain ⟨a,b⟩ := List.forall_mem_cons.mp ok
      simp [scan, a, ih _ b]
  rw [removeDots, pass _ _ h]
  exact join_segments path

theorem idempotent (path : String) : removeDots (removeDots path) = removeDots path :=
  (normal path).fixed

end Uri.Path
