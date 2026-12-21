import Html.Tokenizer

/-! HTML §13.3, escaping a string. Each replacement is applied once.
An attribute uses the double-quoted serialization form. -/
namespace Html

def escapeKey (attr : Bool) (c : Char) : Option String :=
  if c = '&' then some "amp;"
  else if c = '\u00A0' then some "nbsp;"
  else if c = '<' then some "lt;"
  else if c = '>' then some "gt;"
  else if attr ∧ c = '"' then some "quot;"
  else none

def escapeChar (attr : Bool) (c : Char) : List Char :=
  match escapeKey attr c with
  | some key => '&' :: key.toList
  | none => [c]

/-- NUL and CR would be diagnosed or changed by tokenization and
preprocessing. Require no input-stream diagnostics for the other scalars. -/
def CleanText (cs : List Char) : Prop :=
  ∀ c ∈ cs, c ≠ '\x00' ∧ c ≠ '\r' ∧ ¬ Noncharacter c ∧ (Control c → Tokenizer.space c)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 2000000 in
theorem escapeKey_entry {attr c key} (h : escapeKey attr c = some key) :
    (key, [c]) ∈ Entities.table ∧ key.toList.getLast? = some ';' ∧ '\r' ∉ key.toList := by
  unfold escapeKey at h
  repeat' split at h
  all_goals cases h
  all_goals first | subst c | (rename_i hc; obtain ⟨_, rfl⟩ := hc)
  all_goals decide +kernel

theorem escapeChar_no_cr (attr : Bool) {c : Char} (h : c ≠ '\r') : '\r' ∉ escapeChar attr c := by
  unfold escapeChar
  split
  · simp [(escapeKey_entry (by assumption)).2.2]
  · simp [Ne.symm h]

theorem escape_no_cr {cs} (h : CleanText cs) (attr : Bool) :
    '\r' ∉ cs.flatMap (escapeChar attr) := by
  intro mem
  obtain ⟨c, hc, m⟩ := List.mem_flatMap.mp mem
  exact escapeChar_no_cr attr (h c hc).2.1 m

end Html
