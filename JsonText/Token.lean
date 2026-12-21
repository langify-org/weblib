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

end Token
end JsonText
