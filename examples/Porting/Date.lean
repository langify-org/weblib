import Abnf.Notation
import Abnf.Witness
import JsonText.Number
import Std.Time.Date

/-! RFC 3339 §§5.6–5.7. The grammar constrains the spelling, while the
calendar constrains the value. This example covers full-date only. -/
namespace FullDate
open Std.Time Abnf

def grammar : Grammar := abnf% r#"
date-fullyear = 4DIGIT
date-month    = 2DIGIT
date-mday     = 2DIGIT
full-date     = date-fullyear "-" date-month "-" date-mday
"#

def Shape (s : String) : Prop := Accepts grammar "full-date" (s.toList.map Char.toNat)

/-- Read the fields of a word with the above shape. Reject impossible
calendar dates, including February 29 in a common year. -/
def fields (s : String) : Option PlainDate := do
  let [y, m, d] := s.toList.splitOn '-' | none
  let year := JsonText.Number.decimal y
  let month := JsonText.Number.decimal m
  let day := JsonText.Number.decimal d
  if hm : 1 ≤ month ∧ month ≤ 12 then
    if hd : 1 ≤ day ∧ day ≤ 31 then
      PlainDate.ofYearMonthDay? (.ofNat year) (.ofNat month hm) (.ofNat day hd)
    else none
  else none

def Represents (s : String) (date : PlainDate) : Prop := Shape s ∧ fields s = some date

theorem unique (a : Represents s d) (b : Represents s e) : d = e :=
  Option.some.inj (a.2.symm.trans b.2)

example : ∃ d, Represents "2024-02-29" d :=
  ⟨⟨2024, 2, 29, by decide⟩, by apply witness 16; decide +kernel, by decide⟩

example : Shape "2025-02-29" ∧ ¬∃ d, Represents "2025-02-29" d := by
  refine ⟨by apply witness 16; decide +kernel, ?_⟩
  rintro ⟨d, _, ok⟩
  rw [show fields "2025-02-29" = none by decide] at ok
  contradiction

end FullDate
