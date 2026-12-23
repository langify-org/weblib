import HttpDecide.Merge

/-!
# Combining an application-defined field

A local protocol defines Labels as one to three quoted strings under
RFC 9110 §5.6.1. A comma or an empty string is a real label. The
implementation returns the new section and the typed labels. A client
can decode these labels later without reconstructing the grammar.
-/

namespace Labels
open Http

def name := bytes "labels"
def definition := ListAlternative.quoted ⟨1, some 3⟩
def registry : ListRegistry := fun k => if k = name then [definition] else []

theorem registered : definition ∈ registry.lookup name := List.mem_cons_self

def combine (s : Section) : Option (Section × List Quoted) :=
  coalesce registry name registered .quoted s

/-- Whatever empty-slot budget the next reader chooses, it sees the
same ordered labels. In particular a quoted comma survives the merge. -/
theorem preserves (h : combine s = some (t, labels)) (before after : Nat) (qs : List Quoted) :
    definition.Reads before name s qs ↔ definition.Reads after name t qs :=
  ((coalesce_iff registered .quoted).mp h).preserves ListRule.quoted_delimited before after

theorem unrelated (h : combine s = some (t, labels)) (ne : ¬ SameName k name) :
    values k s = values k t :=
  ((coalesce_iff registered .quoted).mp h).other ne

def line (n v : String) : Field := ⟨bytes n, bytes v⟩

example :
    combine [line "Labels" "\"\"", line "B" "1", line "LABELS" "\",\",\"\\a\""] =
    some ([line "Labels" "\"\", \",\",\"\\a\"", line "B" "1"],
      [[], [.plain 44], [.pair 97]]) := by decide +kernel

/-- The bound applies across lines. Both original lines individually
fit in the field's grammar, but together they exceed the maximum. -/
example : combine [line "Labels" "\"a\",\"b\"", line "labels" "\"c\",\"d\""] = none := by
  decide +kernel

/-- A receiver's willingness to ignore an empty slot does not make
the line valid for this sender profile. -/
example : combine [line "Labels" "\"a\",", line "Labels" "\"b\""] = none := by
  decide +kernel

/-- A grammatical list can have the right number of labels and still
exceed the vacancy budget. Inspecting an already bounded input exposes
the exact slots. The comma between the quotes is not a separator. -/
example (n : Nat) : ListRule.Scanner.quoted.receive ⟨1, some 1⟩ n
    (bytes ",\",\",") = some [[.plain 44]] ↔ 2 ≤ n := by
  have read : ListRule.Scanner.quoted.inspect (bytes ",\",\",") =
      some [none, some [.plain 44], none] := by decide +kernel
  rw [ListRule.Scanner.receive_of_inspect read]
  change (_ ∧ 2 ≤ n ∧ [[Fragment.plain 44]] = _) ↔ _
  simp [Bounds.Allows]

#guard ListRule.Scanner.quoted.inspect (bytes "\"unclosed") == none

end Labels
