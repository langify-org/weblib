import JsonText.Number
import JsonText.Unicode

namespace JsonText

/-- §2. Structural characters, the three literals, numbers and strings. -/
inductive Token where
  | beginArray | endArray | beginObject | endObject | colon | comma
  | null | boolean (b : Bool) | num (n : Number) | str (s : Units)
  deriving DecidableEq, Repr

namespace Token

def ws (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

private def hex (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def hex4 (a b c d : Char) : Option CodeUnit := do
  let n := (((← hex a) * 16 + (← hex b)) * 16 + (← hex c)) * 16 + (← hex d)
  if h : n < 65536 then some ⟨n, h⟩ else none

private def short : Char → Option CodeUnit
  | '"' => some 34
  | '\\' => some 92
  | '/' => some 47
  | 'b' => some 8
  | 'f' => some 12
  | 'n' => some 10
  | 'r' => some 13
  | 't' => some 9
  | _ => none

/-- §7. After the opening quote, consume through the closing quote. -/
def quoted : List Char → Option (Units × List Char)
  | '"' :: rest => some ([], rest)
  | '\\' :: 'u' :: a :: b :: c :: d :: rest => do
    let u ← hex4 a b c d
    let (us, tail) ← quoted rest
    return (u :: us, tail)
  | '\\' :: c :: rest => do
    let u ← short c
    let (us, tail) ← quoted rest
    return (u :: us, tail)
  | '\\' :: [] => none
  | c :: rest => do
    guard (0x20 ≤ c.toNat)
    let (us, tail) ← quoted rest
    return (Units.scalar c ++ us, tail)
  | [] => none

/-- §§2–3. Only the four JSON whitespace characters may precede a token. -/
def next (input : List Char) : Option (Token × List Char) :=
  match input.dropWhile ws with
  | '[' :: cs => some (.beginArray, cs)
  | ']' :: cs => some (.endArray, cs)
  | '{' :: cs => some (.beginObject, cs)
  | '}' :: cs => some (.endObject, cs)
  | ':' :: cs => some (.colon, cs)
  | ',' :: cs => some (.comma, cs)
  | 'n' :: 'u' :: 'l' :: 'l' :: cs => some (.null, cs)
  | 't' :: 'r' :: 'u' :: 'e' :: cs => some (.boolean true, cs)
  | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: cs => some (.boolean false, cs)
  | '"' :: cs => (fun (s, rest) => (.str s, rest)) <$> quoted cs
  | cs => (fun (n, rest) => (.num n, rest)) <$> Number.read cs

private theorem quoted_lt (h : quoted cs = some (s, rest)) : rest.length < cs.length := by
  rw [quoted.eq_def] at h
  split at h
  · cases h; simp
  all_goals try contradiction
  all_goals
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_, _⟩, p, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have := quoted_lt p
    simp only [List.length_cons]
    omega
termination_by cs.length

/-- Every token consumes at least one character. -/
theorem progress (h : next cs = some (t, rest)) : rest.length < cs.length := by
  have bound : (cs.dropWhile ws).length ≤ cs.length := (List.dropWhile_sublist _).length_le
  unfold next at h
  generalize cs.dropWhile ws = xs at h bound
  split at h
  all_goals try cases h; simp only [List.length_cons] at bound; omega
  · obtain ⟨⟨_, _⟩, p, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    have := quoted_lt p
    simp only [List.length_cons] at bound
    omega
  · obtain ⟨⟨_, _⟩, p, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    exact Nat.lt_of_lt_of_le (Number.progress p) bound

private theorem nibble (n : Nat) : ∃ c, hex c = some (n % 16) := by
  have h : ∀ d : Fin 16,
      hex (Char.ofNat (if d.val < 10 then d.val + 48 else d.val + 55)) = some d.val := by
    decide
  exact ⟨_, h ⟨n % 16, by omega⟩⟩

private theorem quad (u : CodeUnit) : ∃ a b c d, hex4 a b c d = some u := by
  obtain ⟨a, ha⟩ := nibble (u.val / 4096)
  obtain ⟨b, hb⟩ := nibble (u.val / 256)
  obtain ⟨c, hc⟩ := nibble (u.val / 16)
  obtain ⟨d, hd⟩ := nibble u.val
  refine ⟨a, b, c, d, ?_⟩
  simp [hex4, ha, hb, hc, hd]
  refine ⟨by omega, Fin.ext ?_⟩
  dsimp; omega

private theorem quote_units (us : Units) :
    ∃ cs, ∀ rest, quoted (cs ++ rest) = some (us, rest) := by
  induction us with
  | nil => exact ⟨['"'], fun _ => rfl⟩
  | cons u us ih =>
    obtain ⟨cs, h⟩ := ih
    obtain ⟨a,b,c,d,eq⟩ := quad u
    refine ⟨'\\' :: 'u' :: a :: b :: c :: d :: cs, fun rest => ?_⟩
    simp only [List.cons_append]
    rw [quoted.eq_def]
    simp [eq, h]

/-- Every token has a spelling, separated from what follows by one space. -/
theorem writable (t : Token) (rest : List Char) :
    ∃ cs, next cs = some (t, ' ' :: rest) := by
  cases t with
  | beginArray => exact ⟨'[' :: ' ' :: rest, rfl⟩
  | endArray => exact ⟨']' :: ' ' :: rest, rfl⟩
  | beginObject => exact ⟨'{' :: ' ' :: rest, rfl⟩
  | endObject => exact ⟨'}' :: ' ' :: rest, rfl⟩
  | colon => exact ⟨':' :: ' ' :: rest, rfl⟩
  | comma => exact ⟨',' :: ' ' :: rest, rfl⟩
  | null => exact ⟨"null ".toList ++ rest, rfl⟩
  | boolean b =>
    cases b
    · exact ⟨"false ".toList ++ rest, rfl⟩
    · exact ⟨"true ".toList ++ rest, rfl⟩
  | num n =>
    obtain ⟨cs,h⟩ := n.writable
    refine ⟨(if n.negative then '-' :: '0' :: cs else '0' :: cs) ++ ' ' :: rest, ?_⟩
    specialize h rest
    by_cases neg : n.negative <;> simp only [neg, ↓reduceIte] at h ⊢ <;>
      exact congrArg (Option.map (fun p : Number × List Char => (Token.num p.1, p.2))) h
  | str s =>
    obtain ⟨cs,h⟩ := quote_units s
    exact ⟨'"' :: (cs ++ ' ' :: rest),
      congrArg (Option.map fun p : Units × List Char => (Token.str p.1, p.2)) (h (' ' :: rest))⟩

end Token
end JsonText
