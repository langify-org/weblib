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

theorem encode_injective (h : encode p = encode q) : p = q := by
  have hs := segments p [] (by simp)
  rw [h, segments q [] (by simp)] at hs
  have same := (List.cons.inj hs.symm).2
  clear hs h
  induction p generalizing q with
  | nil => simpa using same
  | cons a p ih =>
    cases q with
    | nil => contradiction
    | cons b q =>
      obtain ⟨heads, tails⟩ := List.cons.inj same
      rw [token_injective (String.toList_injective heads), ih tails]

end JsonPointer
