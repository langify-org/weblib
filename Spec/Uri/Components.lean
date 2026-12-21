/-! RFC 3986 §§3, 5.2.1 and 5.3. Split only at literal delimiters.
A present, empty component is different from an absent one. -/
namespace Uri

@[ext] structure Components where
  scheme : Option String := none
  authority : Option String := none
  path : String := ""
  query : Option String := none
  fragment : Option String := none
  deriving Repr, DecidableEq

private def marked (mark : String) (value : Option String) : String :=
  match value with
  | none => ""
  | some v => mark ++ v

private def schemePart : Option String → String
  | none => ""
  | some scheme => scheme ++ ":"

def Components.render (c : Components) : String :=
  schemePart c.scheme ++ (marked "//" c.authority ++ c.path) ++
    marked "?" c.query ++ marked "#" c.fragment

/-- Keep all occurrences after the first delimiter inside the second part. -/
private def cut (mark : Char) (s : String) : String × Option String :=
  match s.toList.splitOn mark with
  | x :: y :: ys => (.ofList x, some (.ofList ([mark].intercalate (y :: ys))))
  | _ => (s, none)

private theorem cut_eq (mark : Char) (s : String) :
    (cut mark s).1 ++ marked (String.singleton mark) (cut mark s).2 = s := by
  have h := List.intercalate_splitOn (xs := s.toList) mark
  unfold cut
  split
  · rename_i eq
    rw [eq, List.intercalate_cons_cons] at h
    apply String.toList_injective
    simpa [marked, List.append_assoc] using h
  · simp [marked]

private def scheme (s : String) : Option String × String :=
  match cut ':' s with
  | (prefixName, some rest) =>
    if prefixName.toList.contains '/' then (none, s) else (some prefixName, rest)
  | _ => (none, s)

private theorem scheme_eq (s : String) :
    schemePart (scheme s).1 ++ (scheme s).2 = s := by
  have h := cut_eq ':' s
  unfold scheme
  split
  · rename_i eq
    split
    · simp [schemePart]
    · rw [eq] at h
      simpa [schemePart, marked, String.append_assoc] using h
  · simp [schemePart]

private def authority (s : String) : Option String × String :=
  match s.toList with
  | '/' :: '/' :: cs =>
    let (host, path) := cut '/' (.ofList cs)
    (some host, marked "/" path)
  | _ => (none, s)

private theorem authority_eq (s : String) :
    marked "//" (authority s).1 ++ (authority s).2 = s := by
  unfold authority
  split
  · rename_i cs eq
    have h := cut_eq '/' (String.ofList cs)
    change "//" ++ _ ++ marked "/" _ = _
    rw [String.append_assoc, show String.singleton '/' = "/" from rfl] at * <;> try rfl
    rw [h]
    apply String.toList_injective
    simp [eq]
  · simp [marked]

/-- Decomposition does not perform validation or percent decoding. -/
def split (s : String) : Components :=
  let (rest, fragment) := cut '#' s
  let (rest, query) := cut '?' rest
  let (scheme, rest) := scheme rest
  let (authority, path) := authority rest
  {scheme, authority, path, query, fragment}

/-- Splitting and recomposing preserves the exact spelling, even on inputs
outside the grammar. This direction alone does not certify the partition. -/
theorem render_split (s : String) : (split s).render = s := by
  simp only [split, Components.render, authority_eq, scheme_eq]
  have h := cut_eq '?' (cut '#' s).1
  have k := cut_eq '#' s
  rw [show String.singleton '?' = "?" from rfl] at h
  rw [show String.singleton '#' = "#" from rfl] at k
  rw [h, k]

theorem no_fragment (h : '#' ∉ s.toList) : (split s).fragment = none := by
  simp only [split, cut, List.splitOn_eq_singleton h]

theorem split_fragment (s : String) : split ("#" ++ s) = {fragment := some s} := by
  have h : cut '#' ("#" ++ s) = ("", some s) := by
    have ne := List.splitOn_ne_nil '#' s.toList
    have eq := List.intercalate_splitOn (xs := s.toList) '#'
    unfold cut
    rw [String.toList_append, show "#".toList = ['#'] from rfl, List.singleton_append,
      List.splitOn_cons_eq_ite_modifyHead, ite_eq_left (by decide)]
    cases p : s.toList.splitOn '#' with
    | nil => contradiction
    | cons x xs =>
      rw [p] at eq
      simp [eq]
  rw [split, h]
  rfl

theorem split_injective (h : split s = split t) : s = t := by
  simpa [render_split] using congrArg Components.render h

end Uri
