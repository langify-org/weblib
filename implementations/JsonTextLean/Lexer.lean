import JsonText

namespace JsonText

/-- Produce all tokens, failing if any non-whitespace input is left over. -/
def tokens (cs : List Char) : Option (List Token) :=
  match _h : Token.next cs with
  | none => if spells [] cs then some [] else none
  | some (t, rest) => (t :: ·) <$> tokens rest
termination_by cs.length
decreasing_by exact Token.progress _h

theorem tokens_iff : tokens cs = some ts ↔ spells ts cs := by
  induction ts generalizing cs with
  | nil =>
    rw [tokens.eq_def]
    split
    · split <;> simp [*]
    · rename_i h
      have no : ¬ spells [] cs := fun p => by rw [spells_nil_no_token p] at h; contradiction
      simp [no, Option.map_eq_some_iff]
  | cons t ts ih =>
    rw [spells, tokens.eq_def]
    split
    · split <;> simp [*]
    · simp [Option.map_eq_some_iff, *]
      rw [and_comm, @eq_comm Token _ t]

end JsonText
