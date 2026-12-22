import Http.Message

/-!
# Content-Length (RFC 9110, June 2022, §§8.6, 17.5)

Field occurrences contain extracted values, with outer whitespace already
removed. Membership in the decimal language, recovery of repeated values,
the choice of the length being described and advice on presence are
different questions. No conversion to a machine integer is needed.
-/
namespace Http.ContentLength

def Represents (raw : String) (n : Nat) : Prop := Abnf.Decimal.Represents raw n

theorem Represents.unique (x : Represents raw n) (y : Represents raw m) : n = m :=
  x.2.2.symm.trans y.2.2

theorem Represents.pad (h : Represents raw n) : Represents ("0" ++ raw) n := by
  simp only [Represents, Abnf.Decimal.Represents, String.toList_append] at *
  refine ⟨by simp, ?_, ?_⟩
  · simpa using h.2.1
  · exact h.2.2

/-- A sender uses a single numeral. The optional RFC 9110 repair
requires genuine repetition. RFC 9112 also consults the recipient's
list rule when interpreting an otherwise invalid length for framing. -/
inductive Policy where
  | strict
  | repair
  | recipient (emptyBudget : Nat)
  deriving Repr, DecidableEq

def segments (lines : List String) := lines.flatMap (·.splitOn ",")

def Slots (lines slots : List String) : Prop := Each Trimmed (segments lines) slots

def Members (p : Policy) (lines members : List String) : Prop :=
  (∀ s ∈ lines, FieldValue s) ∧
    match p with
    | .strict => lines.length = 1 ∧ members = lines
    | .repair => Slots lines members
    | .recipient k => ∃ slots, Slots lines slots ∧ slots.count "" ≤ k ∧
        members = slots.filter (· != "")

/-- Nonempty and universally equal in *numeric* value. Neither an
empty list nor truncation to the first or last value is a reading. -/
def Agreement (members : List String) (n : Nat) : Prop :=
  members ≠ [] ∧ ∀ raw ∈ members, Represents raw n

theorem Agreement.unique (h : Agreement xs n) (g : Agreement xs m) : n = m := by
  cases xs with
  | nil => exact False.elim (h.1 rfl)
  | cons a as => exact (h.2 a (by simp)).unique (g.2 a (by simp))

theorem Agreement.no_conflict (a : x ∈ xs) (b : y ∈ xs) (p : Represents x i)
    (q : Represents y j) (different : i ≠ j) : ¬ Agreement xs k := by
  intro h
  exact different ((p.unique (h.2 _ a)).trans ((h.2 _ b).unique q))

def Reads (p : Policy) (lines : List String) (n : Nat) : Prop :=
  ∃ members, Members p lines members ∧ Agreement members n

/-- The forwarded value is either absent on both sides or one valid
decimal representing the sole recovered length. A known framing or
metadata length is an independent constraint. -/
def Forwards (p : Policy) (known : Option Nat) (lines : List String) (out : Option String) : Prop :=
  (p = .strict ∨ p = .repair) ∧
    ((lines = [] ∧ out = none) ∨
      ∃ n raw, Reads p lines n ∧ out = some raw ∧ Represents raw n ∧
        ∀ expected, known = some expected → expected = n)

def Request (enclosed : Nat) (field : Option String) : Prop :=
  ∀ raw, field = some raw → Represents raw enclosed

def RequestAdvice (meaningful hasContent transfer provided : Bool) : Prop :=
  (meaningful → transfer = false → provided) ∧
  (hasContent = false → meaningful = false → provided = false)

/-- The optional size of the hypothetical GET (for HEAD) or 200
response (for conditional GET). Absence means no evidence of that size.
Actual enclosed octets can be known even if not known at header time. -/
structure Context where
  method : String
  status : Nat
  hypothetical : Option Nat
  enclosed : Nat
  deriving Repr, DecidableEq

def Context.Forbidden (c : Context) : Prop :=
  Interim c.status ∨ c.status = 204 ∨ (c.method = "CONNECT" ∧ Successful c.status)

def Context.Hypothetical (c : Context) : Prop :=
  c.method = "HEAD" ∨ c.status = 304

def Context.Describes (c : Context) (n : Nat) : Prop :=
  ¬c.Forbidden ∧
    ((c.Hypothetical ∧ c.hypothetical = some n) ∨ (¬c.Hypothetical ∧ c.enclosed = n))

def Context.Response (c : Context) (field : Option String) : Prop :=
  ∀ raw, field = some raw → ∃ n, Represents raw n ∧ c.Describes n

theorem Context.Response.omit {c : Context} (h : c.Response field) (ban : c.Forbidden) : field = none := by
  cases field with
  | none => rfl
  | some _ => obtain ⟨_,_,no,_⟩ := h _ rfl; contradiction

def Context.Advice (c : Context) (transfer knownBefore provided : Bool) : Prop :=
  ¬c.Forbidden → ¬c.Hypothetical → transfer = false → knownBefore → provided

end Http.ContentLength
