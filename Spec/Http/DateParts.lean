import Abnf.Decimal
import Http.DateSpelling
import Http.Timestamp

/-!
# Calendar components of an HTTP-date
RFC 9110 §5.6.7. The numeric projection keeps the format and the
actual weekday tag. It intentionally forgets whether an asctime
single-digit day was space- or zero-padded.
-/

namespace Http.Date

/-- Only a proven ASCII digit crosses into the character-based
decimal semantics shared with URI, JSON and SSE. -/
private def digitChar (d : Digit) : Char :=
  Char.ofNatAux d.val (by have := d.property; simp [Nat.isValidChar]; omega)

private def value (ds : List Digit) : Nat := Abnf.Decimal.value (ds.map digitChar)

def decimal (ds : Digits n) : Nat := value ds.toList

private theorem snoc (d : Digit) (ds : List Digit) :
    value (d :: ds).reverse = 10 * value ds.reverse + (d.val - 48) := by
  simp only [List.reverse_cons, value, List.map_append, Abnf.Decimal.value, List.foldl_append]
  rfl

private theorem value_unique (x y : List Digit) (len : x.length = y.length)
    (eq : value x.reverse = value y.reverse) : x = y := by
  induction x generalizing y with
  | nil => exact (List.length_eq_zero_iff.mp len.symm).symm
  | cons a xs ih =>
    cases y with
    | nil => contradiction
    | cons b ys =>
      have := a.property
      have := b.property
      rw [snoc, snoc] at eq
      have same : a = b := Subtype.ext (by omega)
      rw [same, ih ys (by simpa using len) (by omega)]

theorem decimal_unique {x y : Digits n} (eq : decimal x = decimal y) : x = y := by
  apply Vector.toList_inj.mp
  apply List.reverse_inj.mp
  exact value_unique _ _ (by simp) (by simp; exact eq)

private theorem value_bound (xs : List Digit) : value xs.reverse < 10 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons d ds ih =>
    have := d.property
    rw [snoc, List.length_cons, Nat.pow_succ]
    omega

theorem decimal_bound (ds : Digits n) : decimal ds < 10 ^ n := by
  simpa [decimal] using value_bound ds.toList.reverse

/-- Combine year, month and day numbers with a typed time of day. -/
def stamp (y m d : Nat) (v : time.Value) : Timestamp :=
  let (h, _, mi, _, s) := v
  ⟨y, m, d, decimal h, decimal mi, decimal s⟩

def fromIMF (v : imf.Value) : Parts :=
  let (wd, _, _, (day, _, mon, _, year), _, tod, _, _) := v
  ⟨.imf, (Labels.shortDays.index wd).val + 1,
    stamp (decimal year) ((Labels.months.index mon).val + 1) (decimal day) tod⟩

def fromRFC850 (v : rfc850.Value) : Parts :=
  let (wd, _, _, (day, _, mon, _, year), _, tod, _, _) := v
  ⟨.rfc850, (Labels.longDays.index wd).val + 1,
    stamp (decimal year) ((Labels.months.index mon).val + 1) (decimal day) tod⟩

def fromAsctime (v : asctime.Value) : Parts :=
  let (wd, _, (mon, _, day), _, tod, _, year) := v
  let d := Sum.elim (decimal (n := 2)) (fun p : Literal 32 × Digits 1 => decimal p.2) day
  ⟨.asctime, (Labels.shortDays.index wd).val + 1,
    stamp (decimal year) ((Labels.months.index mon).val + 1) d tod⟩

def parts : syntaxTree.Value → Parts := Sum.elim fromIMF (Sum.elim fromRFC850 fromAsctime)

/-- All three formats. Retain the tree or the original octets if
the particular asctime padding matters. -/
def Reads (s : Octets) (p : Parts) : Prop := ∃ v, s = spell v ∧ parts v = p

theorem reads_iff : (∃ p, Reads s p) ↔ Syntax "HTTP-date" s := by
  rw [syntax_iff]
  exact ⟨fun ⟨_, v, e, _⟩ => ⟨v, e⟩, fun ⟨v, e⟩ => ⟨_, v, e, rfl⟩⟩

theorem Reads.unique (a : Reads s p) (b : Reads s q) : p = q := by
  obtain ⟨_, x, rfl⟩ := a
  obtain ⟨_, y, rfl⟩ := b
  exact congrArg parts (spell_unique (x.symm.trans y))

theorem Reads.preferred (h : Reads s p) (fmt : p.format = .imf) :
    ∃ v : imf.Value, s = spell (.inl v) ∧ p = fromIMF v := by
  obtain ⟨v, rfl, rfl⟩ := h
  change Sum imf.Value (Sum rfc850.Value asctime.Value) at v
  rcases v with v | v | v
  · exact ⟨_, rfl, rfl⟩
  · contradiction
  · contradiction

end Http.Date
