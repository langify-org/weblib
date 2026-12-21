import Abnf.Notation
import Abnf.Codec
import Std.Time.Date

/-! RFC 3339 §§5.6–5.7. The grammar constrains the spelling, while the
calendar constrains the value. This covers full-date only, with the calendar of Std.Time.PlainDate. -/
namespace FullDate
open Std.Time Abnf

def grammar : Grammar := abnf% r#"
date-fullyear = 4DIGIT
date-month    = 2DIGIT
date-mday     = 2DIGIT
full-date     = date-fullyear "-" date-month "-" date-mday
"#

def Shape (s : String) : Prop := Accepts grammar "full-date" (s.toList.map Char.toNat)

def date := codec grammar "full-date"

abbrev Digit := Codec.Terminal 48 57

private def decimal (xs : Vector Digit n) :=
  xs.foldl (fun value digit => 10 * value + (digit.val - 48)) 0

/-- The grammar supplies three fixed-width fields and both separators.
Only the calendar rules remain to be supplied by the application. -/
def calendar (v : date.Value) : Option PlainDate := do
  let (y, _, m, _, d) := v
  let year := decimal y
  let month := decimal m
  let day := decimal d
  if hm : 1 ≤ month ∧ month ≤ 12 then
    if hd : 1 ≤ day ∧ day ≤ 31 then
      PlainDate.ofYearMonthDay? (.ofNat year) (.ofNat month hm) (.ofNat day hd)
    else none
  else none

def parse (s : String) := date.parse (s.toList.map Char.toNat)

theorem parse_iff : (parse s).isSome ↔ Shape s := date.parse_iff

private def digits (v : Vector Digit n) := v.toList.flatMap fun d => [d.val]

private theorem digits_eq (x y : Vector Digit n) : digits x = digits y ↔ x = y := by
  have asMap (z : Vector Digit n) : digits z = z.toList.map Subtype.val := by
    simp [digits, List.map_eq_flatMap]
  rw [asMap, asMap, List.map_inj_right (fun _ _ => Subtype.ext), Vector.toList_inj]

/-- Fixed-width fields give a unique split. No ambiguity assumption is
imposed on other grammars. -/
theorem unambiguous (a b : date.Value) (h : date.render a = date.render b) : a = b := by
  have width {n : Nat} (x : Vector Digit n) : (digits x).length = n := by
    simp [digits]
  rcases a with ⟨y, s, m, t, d⟩
  rcases b with ⟨y', s', m', t', d'⟩
  change digits y ++ s.val :: (digits m ++ t.val :: digits d) =
    digits y' ++ s'.val :: (digits m' ++ t'.val :: digits d') at h
  obtain ⟨yy, rest⟩ := List.append_inj h (by exact (width _).trans (width _).symm)
  obtain ⟨ss, rest⟩ := List.cons.inj rest
  obtain ⟨mm, rest⟩ := List.append_inj rest (by exact (width _).trans (width _).symm)
  obtain ⟨tt, dd⟩ := List.cons.inj rest
  exact Prod.ext ((digits_eq ..).mp yy) (Prod.ext (Subtype.ext ss)
    (Prod.ext ((digits_eq ..).mp mm) (Prod.ext (Subtype.ext tt) ((digits_eq ..).mp dd))))

def Represents (s : String) (d : PlainDate) : Prop :=
  ∃ v, date.render v = s.toList.map Char.toNat ∧ calendar v = some d

theorem represents_iff : Represents s d ↔ (parse s).bind calendar = some d := by
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨v, h, ok⟩
    exact ⟨v, by unfold parse; rw [← h, date.parse_render unambiguous], ok⟩
  · rintro ⟨v, h, ok⟩
    exact ⟨v, date.render_parse h, ok⟩

theorem unique (a : Represents s d) (b : Represents s e) : d = e :=
  Option.some.inj ((represents_iff.mp a).symm.trans (represents_iff.mp b))

/-- A full date must denote an actual calendar day. -/
def Valid (s : String) : Prop := ∃ d, Represents s d

def isValid (s : String) : Bool := ((parse s).bind calendar).isSome

theorem isValid_iff : isValid s = true ↔ Valid s := by
  simp only [isValid, Valid, Option.isSome_iff_exists, represents_iff]

theorem Valid.shape (h : Valid s) : Shape s := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨v, hv, _⟩ := Option.bind_eq_some_iff.mp (represents_iff.mp hd)
  exact parse_iff.mp (Option.isSome_iff_exists.mpr ⟨v, hv⟩)

end FullDate
