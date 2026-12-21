import JsonText

namespace JsonText.Parser

/-- Recursion is bounded by token count. Every descent passes an opening
delimiter or a comma. A sibling gets the same bound as its predecessor. -/
abbrev Reader (α : Type) := Nat → List Token → Option (α × List Token)

mutual
  def value : Reader Value
    | _ + 1, .null :: ts => some (.null, ts)
    | _ + 1, .boolean b :: ts => some (.boolean b, ts)
    | _ + 1, .num n :: ts => some (.num n, ts)
    | _ + 1, .str s :: ts => some (.str s, ts)
    | _ + 1, .beginArray :: .endArray :: ts => some (.arr [], ts)
    | n + 1, .beginArray :: ts => do
      let (v, mid) ← value n ts
      let (vs, rest) ← elements n mid
      return (.arr (v :: vs), rest)
    | _ + 1, .beginObject :: .endObject :: ts => some (.obj [], ts)
    | n + 1, .beginObject :: .str k :: .colon :: ts => do
      let (v, mid) ← value n ts
      let (fs, rest) ← members n mid
      return (.obj ((k,v) :: fs), rest)
    | _, _ => none

  def elements : Reader (List Value)
    | _ + 1, .endArray :: ts => some ([], ts)
    | n + 1, .comma :: ts => do
      let (v, mid) ← value n ts
      let (vs, rest) ← elements n mid
      return (v :: vs, rest)
    | _, _ => none

  def members : Reader (List (Units × Value))
    | _ + 1, .endObject :: ts => some ([], ts)
    | n + 1, .comma :: .str k :: .colon :: ts => do
      let (v, mid) ← value n ts
      let (fs, rest) ← members n mid
      return ((k,v) :: fs, rest)
    | _, _ => none
end

end JsonText.Parser
