import JsonPointer
import JsonSchema.Document.Vocabulary

/-! RFC 6901 examples at the boundaries between spelling and evaluation. -/
open JsonPointer JsonText

-- Validation §7.3.7. A provider using this check discharges the proof
-- obligation for this individual format, independently of its other checks.
example (provider : JsonSchema.Draft202012.Formats)
    (h : provider.lookup "json-pointer" = some isPointer) :
    provider.Implements "json-pointer" JsonPointer.Syntax :=
  ⟨_, h, fun _ => isPointer_iff⟩

-- The empty pointer and one empty member name are different.
example : encode [] = "" := by decide
example : encode [""] = "/" := by decide

-- Decoding "~01" in the other order would yield "/".
example : decodeToken "~01" = some "~1" := by
  rw [← show encodeToken "~1" = "~01" by decide, roundtrip]

example : ¬JsonPointer.Syntax "/~2" := by
  rw [← isPointer_iff]
  decide

-- URI payloads have no leading '#'. Both layers decode exactly once.
example : decodeFragment "/%E4%BA%AC%7e1a" = some ["京/a"] := by decide +kernel
example : decodeFragment "/%252F" = some ["%2F"] := by decide +kernel
example : decodeFragment "/%FF" = none := by decide +kernel
example : decodeFragment "/#bad" = none := by decide +kernel
example : decodeFragment (fragment ["", "京/a", "~", "%2F"]) =
    some ["", "京/a", "~", "%2F"] := fragment_roundtrip _

-- A slash inside a key never aliases an extra traversal step.
example : encode ["a/b"] ≠ encode ["a", "b"] := by
  intro eq
  have := encode_injective eq
  contradiction

-- The very same token is fine as an object name and invalid as an array index.
example : Selects (.obj [(Units.encode "01", .null)]) "/01" .null := by
  refine ⟨["01"], by decide, .next (w := .null) ?_ .root⟩
  rfl

example (items : List Value) (v : Value) : ¬ Selects (.arr items) "/01" v := by
  rw [← show encode ["01"] = "/01" by decide, selects_encode_iff]
  intro h
  cases h with
  | next step _ =>
    have invalid : ¬ArrayIndex "01" := by
      rw [arrayIndex_iff]
      change ¬ (['0', '1'] = _ ∨ ∃ c cs, ['0', '1'] = c :: cs ∧ _)
      simp
    exact invalid step.1

-- Duplicates are ambiguous even if the two values agree.
example (k : String) (v : Value) :
    ¬ Step (.obj [(Units.encode k, v), (Units.encode k, v)]) k v := by
  simp [Step]
