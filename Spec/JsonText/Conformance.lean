import JsonText.Uniqueness

namespace JsonText

/-- §9. The acceptance obligation within declared resource limits. The RFC
allows extensions. This clause alone says nothing about the returned value. -/
def AcceptsWithin (within : String → Value → Prop) (read : String → Option α) : Prop :=
  ∀ s v, Text s v → within s v → (read s).isSome

/-- §10. The output of a generator must obey the grammar. -/
def Generates (write : α → String) : Prop := ∀ x, Grammatical (write x)

/-- A stronger contract for a parser that returns precisely the grammar tree,
without limits or extensions. -/
def ExactParser (read : String → Option Value) : Prop :=
  ∀ s v, read s = some v ↔ Text s v

/-- An encoder also preserves the intended tree. Its domain can be a subtype. -/
def Encodes (meaning : α → Value) (write : α → String) : Prop :=
  ∀ x, Text (write x) (meaning x)

variable {read other : String → Option Value}

theorem ExactParser.accepts (h : ExactParser read) (within) : AcceptsWithin within read :=
  fun s v p _ => Option.isSome_iff_exists.mpr ⟨v, (h s v).mpr p⟩

theorem Encodes.generates (h : Encodes meaning write) : Generates write :=
  fun x => ⟨_, h x⟩

theorem ExactParser.roundtrip (p : ExactParser read) (g : Encodes meaning write) (x) :
    read (write x) = some (meaning x) :=
  (p _ _).mpr (g x)

theorem ExactParser.agree (p : ExactParser read) (q : ExactParser other) : read = other := by
  funext s
  cases a : read s with
  | some v => exact ((q s v).mpr ((p s v).mp a)).symm
  | none =>
    cases b : other s with
    | none => rfl
    | some v => exact a.symm.trans ((p s v).mpr ((q s v).mp b))

end JsonText
