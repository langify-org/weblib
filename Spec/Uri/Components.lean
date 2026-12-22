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

def marked (mark : String) (value : Option String) : String :=
  match value with
  | none => ""
  | some v => mark ++ v

def schemePart : Option String → String
  | none => ""
  | some scheme => scheme ++ ":"

def Components.render (c : Components) : String :=
  schemePart c.scheme ++ (marked "//" c.authority ++ c.path) ++
    marked "?" c.query ++ marked "#" c.fragment

/-- Keep all occurrences after the first delimiter inside the second part. -/
def cut (mark : Char) (s : String) : String × Option String :=
  match s.toList.splitOn mark with
  | x :: y :: ys => (.ofList x, some (.ofList ([mark].intercalate (y :: ys))))
  | _ => (s, none)

theorem cut_eq (mark : Char) (s : String) :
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

/-- The suffix may contain more delimiters, including at its start. -/
theorem cut_mark {x : String} (h : d ∉ x.toList) (y : String) :
    cut d (x ++ String.singleton d ++ y) = (x, some y) := by
  have eq := List.intercalate_splitOn (xs := y.toList) d
  have ne := List.splitOn_ne_nil d y.toList
  simp only [cut, String.toList_append, String.toList_singleton, List.append_assoc,
    List.singleton_append, List.splitOn_append_cons_self_of_not_mem h]
  cases he : y.toList.splitOn d with
  | nil => contradiction
  | cons u us =>
    rw [he] at eq
    simp [eq]

theorem cut_absent {x : String} (h : d ∉ x.toList) : cut d x = (x, none) := by
  simp [cut, List.splitOn_eq_singleton h]

theorem cut_marked {x : String} (h : d ∉ x.toList) (y : Option String) :
    cut d (x ++ marked (String.singleton d) y) = (x, y) := by
  cases y with
  | none => simpa [marked] using cut_absent h
  | some v => simpa only [marked, String.append_assoc] using cut_mark h v

/-- A colon in the first segment would introduce a scheme. -/
def RelativeHead (s : String) : Prop := ':' ∉ s.toList.takeWhile (· != '/')

private theorem scheme_none (h : RelativeHead s) : scheme s = (none,s) := by
  unfold scheme
  split
  · rename_i x y eq
    split
    · rfl
    · rename_i no
      have safe : ∀ c ∈ x.toList, (c != '/') = true := by
        intro c hc
        simp at no
        exact bne_iff_ne.mpr fun e => no (e ▸ hc)
      have back := cut_eq ':' s
      rw [eq] at back
      change x ++ (String.singleton ':' ++ y) = s at back
      unfold RelativeHead at h
      rw [← back, String.toList_append, List.takeWhile_append_of_pos safe] at h
      simp at h
  · rfl

private theorem scheme_some {x : String} (colon : ':' ∉ x.toList) (slash : '/' ∉ x.toList) :
    scheme (schemePart (some x) ++ rest) = (some x,rest) := by
  change scheme (x ++ String.singleton ':' ++ rest) = _
  rw [scheme, cut_mark colon]
  simp [slash]

def NoNetwork (p : String) : Prop := ∀ cs, p.toList ≠ '/' :: '/' :: cs

private theorem authority_none (h : NoNetwork p) : authority p = (none,p) := by
  unfold authority
  split
  · rename_i cs eq
    exact (h cs eq).elim
  · rfl

def SlashPath (p : String) : Prop := p = "" ∨ ∃ rest, p = "/" ++ rest

private theorem authority_some {a : String} (slash : '/' ∉ a.toList) (h : SlashPath p) :
    authority (marked "//" (some a) ++ p) = (some a, p) := by
  obtain ⟨rest,rfl⟩ : ∃ rest, p = marked "/" rest := by
    rcases h with rfl | ⟨rest,rfl⟩
    · exact ⟨none,rfl⟩
    · exact ⟨some rest,rfl⟩
  rw [authority]
  rw [show marked "//" (some a) = "//" ++ a from rfl]
  simp only [String.toList_append, show "//".toList = ['/','/'] from rfl,
    List.cons_append, List.nil_append, String.ofList_append, String.ofList_toList]
  rw [show "/" = String.singleton '/' from rfl, cut_marked slash]

/-- Sufficient lexical conditions for recovering a layout. -/
theorem split_at {s a : Option String} {p : String} {q f : Option String}
    (hash : '#' ∉ (schemePart s ++ (marked "//" a ++ p) ++ marked "?" q).toList)
    (query : '?' ∉ (schemePart s ++ (marked "//" a ++ p)).toList)
    (sch : match s with
      | some x => ':' ∉ x.toList ∧ '/' ∉ x.toList
      | none => RelativeHead (marked "//" a ++ p))
    (auth : match a with
      | some x => '/' ∉ x.toList ∧ SlashPath p
      | none => NoNetwork p) :
    split (Components.mk s a p q f).render = ⟨s,a,p,q,f⟩ := by
  have hs : scheme (schemePart s ++ (marked "//" a ++ p)) = (s,marked "//" a ++ p) := by
    cases s with
    | some x => exact scheme_some sch.1 sch.2
    | none => simpa only [schemePart, String.empty_append] using scheme_none sch
  have ha : authority (marked "//" a ++ p) = (a,p) := by
    cases a with
    | some x => exact authority_some auth.1 auth.2
    | none => simpa only [marked, String.empty_append] using authority_none auth
  have h := cut_marked hash f
  have k := cut_marked query q
  rw [show String.singleton '#' = "#" from rfl] at h
  rw [show String.singleton '?' = "?" from rfl] at k
  simp only [split, Components.render, h, k, hs, ha]

end Uri
