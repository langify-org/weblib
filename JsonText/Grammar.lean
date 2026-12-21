import JsonText.Token

namespace JsonText

/-- §§3–5. Preserve every member in source order. No duplicate policy,
Unicode repair, numeric rounding or object equality is implicit here. -/
inductive Value where
  | null
  | boolean (b : Bool)
  | num (n : Number)
  | str (s : Units)
  | arr (items : List Value)
  | obj (members : List (Units × Value))

/-- Consume exactly these tokens and any trailing whitespace. -/
def spells : List Token → List Char → Bool
  | [], cs => (cs.dropWhile Token.ws).isEmpty
  | t :: ts, cs =>
    match Token.next cs with
    | none => false
    | some (u, rest) => decide (t = u) && spells ts rest

mutual
  /-- `Reads input v rest` consumes one value and leaves `rest` for its parent. -/
  inductive Reads : List Token → Value → List Token → Prop where
    | null : Reads (.null :: ts) .null ts
    | boolean : Reads (.boolean b :: ts) (.boolean b) ts
    | num : Reads (.num n :: ts) (.num n) ts
    | str : Reads (.str s :: ts) (.str s) ts
    | emptyArray : Reads (.beginArray :: .endArray :: ts) (.arr []) ts
    | array : Reads ts v mid → Elements mid vs rest →
        Reads (.beginArray :: ts) (.arr (v :: vs)) rest
    | emptyObject : Reads (.beginObject :: .endObject :: ts) (.obj []) ts
    | object : Reads ts v mid → Members mid fs rest →
        Reads (.beginObject :: .str k :: .colon :: ts) (.obj ((k, v) :: fs)) rest

  /-- §5. After an element, close the array or require a comma and another value. -/
  inductive Elements : List Token → List Value → List Token → Prop where
    | done : Elements (.endArray :: ts) [] ts
    | more : Reads ts v mid → Elements mid vs rest →
        Elements (.comma :: ts) (v :: vs) rest

  /-- §4. Every name, including a repeated name, requires a colon and a value. -/
  inductive Members : List Token → List (Units × Value) → List Token → Prop where
    | done : Members (.endObject :: ts) [] ts
    | more : Reads ts v mid → Members mid fs rest →
        Members (.comma :: .str k :: .colon :: ts) ((k, v) :: fs) rest
end

/-- §2. One complete JSON text, including scalar values at the top level. -/
def Text (s : String) (v : Value) : Prop :=
  ∃ ts, spells ts s.toList ∧ Reads ts v []

def Grammatical (s : String) : Prop := ∃ v, Text s v

end JsonText
