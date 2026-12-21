namespace JsonPointer

/-- RFC 6901 §§3–4. Escaped characters in a token are independent of JSON
string escapes and of percent encoding in a URI fragment. -/
def spell (c : Char) : List Char :=
  if c = '~' then ['~', '0'] else if c = '/' then ['~', '1'] else [c]

def encodeToken (s : String) : String := .ofList (s.toList.flatMap spell)

private def readToken : List Char → Option (List Char)
  | [] => some []
  | '/' :: _ => none
  | '~' :: '0' :: cs => ('~' :: ·) <$> readToken cs
  | '~' :: '1' :: cs => ('/' :: ·) <$> readToken cs
  | '~' :: _ => none
  | c :: cs => (c :: ·) <$> readToken cs

def decodeToken (s : String) : Option String := String.ofList <$> readToken s.toList

private theorem read_spell (cs : List Char) :
    readToken (cs.flatMap spell) = some cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases a : c = '~'
    · subst c; simp [spell, readToken, ih]
    by_cases b : c = '/'
    · subst c; simp [spell, readToken, ih]
    simp [spell, a, b, readToken, ih]

theorem roundtrip (s : String) : decodeToken (encodeToken s) = some s := by
  simp [encodeToken, decodeToken, read_spell]

theorem token_injective (eq : encodeToken s = encodeToken t) : s = t := by
  have := congrArg decodeToken eq
  simpa [roundtrip] using this

def segment (s : String) : String := "/" ++ encodeToken s

def encode (path : List String) : String :=
  String.ofList (path.flatMap fun name => (segment name).toList)

theorem encode_append (xs ys : List String) :
    encode (xs ++ ys) = encode xs ++ encode ys := by
  apply String.toList_injective
  simp [encode]

private theorem separates (key : String) : '/' ∉ (encodeToken key).toList := by
  simp only [encodeToken, String.toList_ofList, List.mem_flatMap]
  rintro ⟨c, _, h⟩
  unfold spell at h
  split at h
  · simp at h
  · split at h <;> simp_all [eq_comm]

private theorem segments (path : List String) (acc : List Char) (h : '/' ∉ acc) :
    (acc ++ (encode path).toList).splitOn '/' =
      acc :: path.map (fun name => (encodeToken name).toList) := by
  induction path generalizing acc with
  | nil => simpa [encode] using List.splitOn_eq_singleton h
  | cons key rest ih =>
    have step : (encode (key :: rest)).toList =
        '/' :: ((encodeToken key).toList ++ (encode rest).toList) := by simp [encode, segment]
    rw [step, List.splitOn_append_cons_self_of_not_mem h, ih _ (separates key)]
    rfl

private theorem spell_read (cs : List Char) (h : readToken cs = some ds) :
    ds.flatMap spell = cs := by
  induction cs using readToken.induct generalizing ds with
  | case1 => cases h; rfl
  | case2 => contradiction
  | case5 => rw [readToken] at h <;> first | assumption | contradiction
  | case3 cs ih | case4 cs ih =>
    rw [readToken] at h <;> try assumption
    obtain ⟨_, ok, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [spell, ih ok]
  | case6 c cs h₁ _ _ h₂ ih =>
    rw [readToken] at h <;> try assumption
    obtain ⟨_, ok, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [spell, show c ≠ '/' from h₁, show c ≠ '~' from h₂, ih ok]

theorem decodeToken_iff : decodeToken s = some key ↔ encodeToken key = s := by
  constructor
  · intro h
    obtain ⟨cs, p, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [encodeToken, spell_read _ p]
  · rintro rfl
    exact roundtrip key

/-- Split on literal slashes before decoding escape sequences. -/
def decode (s : String) : Option (List String) :=
  match s.toList.splitOn '/' with
  | [] :: fields => fields.mapM fun cs => decodeToken (.ofList cs)
  | _ => none

private theorem fields_iff (fields : List (List Char)) (path : List String) :
    fields.mapM (fun cs => decodeToken (.ofList cs)) = some path ↔
      fields = path.map fun k => (encodeToken k).toList := by
  induction fields generalizing path with
  | nil => cases path <;> simp
  | cons cs rest ih =>
    have key (s) : encodeToken s = String.ofList cs ↔ cs = (encodeToken s).toList := by
      rw [← String.toList_inj, String.toList_ofList, eq_comm]
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, ih, decodeToken_iff, key]
    cases path <;> simp [and_assoc, and_left_comm, and_comm]

theorem decode_iff : decode s = some path ↔ encode path = s := by
  have splitPath : (encode path).toList.splitOn '/' =
      [] :: path.map (fun key => (encodeToken key).toList) := segments path [] (by simp)
  constructor
  · intro h
    unfold decode at h
    split at h
    · rename_i fields eq
      rw [(fields_iff fields path).mp h, ← splitPath] at eq
      have same := congrArg (List.intercalate ['/']) eq
      apply String.toList_injective
      simpa [List.intercalate_splitOn] using same.symm
    · contradiction
  · rintro rfl
    simp only [decode, splitPath, fields_iff]

theorem encode_injective (h : encode p = encode q) : p = q :=
  Option.some.inj ((decode_iff.mpr h).symm.trans (decode_iff.mpr rfl))

end JsonPointer
