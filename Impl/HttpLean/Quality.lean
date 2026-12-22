import Http.Quality
import HttpLean.Language

/-! RFC 9110 §§10.1.4, 12.4.2. Scale digits by the missing decimal
places and check the semantic bound before constructing a quality. -/
namespace Http.Quality

def Wire.valid (w : Wire) :=
  w.digits.length ≤ 3 && w.digits.all (fun c => c.isDigit && (!w.one || c == '0'))

theorem Wire.valid_iff : Wire.valid w ↔ Wire.Valid w := by
  simp [valid, Valid, Char.isDigit, Char.le_def]
  grind

def Wire.scale (w : Wire) : Nat :=
  (if w.one then 1000 else 0) + Abnf.Decimal.value w.digits * 10 ^ (3 - w.digits.length)

private theorem exactScale (ok : Wire.Valid w) :
    w.scale * 10 ^ w.digits.length =
      (if w.one then 1000 else 0) * 10 ^ w.digits.length + 1000 * Abnf.Decimal.value w.digits := by
  rw [Wire.scale, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel ok.1]
  congr 1
  exact Nat.mul_comm _ 1000

def Wire.read (w : Wire) : Option Quality :=
  if w.valid then
    if h : w.scale < 1001 then some ⟨w.scale,h⟩ else none
  else none

theorem Wire.read_iff : Wire.read w = some q ↔ Wire.Represents w q := by
  by_cases ok : w.Valid
  · have eqv : q.val * 10 ^ w.digits.length = w.scale * 10 ^ w.digits.length ↔ q.val = w.scale :=
      ⟨Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)),fun e => congrArg (· * _) e⟩
    simp only [read, valid_iff, ok, ite_true, Represents, true_and, ← exactScale ok, eqv]
    split <;> simp [Fin.ext_iff] <;> omega
  · simp [read, valid_iff, Represents, ok]

private theorem decimalBound (ds : List Char) (one : Bool)
    (ok : ∀ c ∈ ds, '0' ≤ c ∧ c ≤ '9' ∧ (one → c = '0')) :
    Abnf.Decimal.value ds < 10 ^ ds.length ∧ (one → Abnf.Decimal.value ds = 0) := by
  rw [← List.reverse_reverse ds] at *
  generalize ds.reverse = l at *
  induction l with
  | nil => simp [Abnf.Decimal.value]
  | cons c xs ih =>
    rw [List.reverse_cons] at ok ⊢
    have prev := ih (fun d h => ok d (by simp [h]))
    have last := ok c (by simp)
    have upper : c.toNat ≤ 57 := last.2.1
    simp only [Abnf.Decimal.value, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.length_append, List.length_singleton, Nat.pow_succ] at *
    have zero : '0'.toNat = 48 := rfl
    constructor
    · omega
    · intro h
      rw [prev.2 h, last.2.2 h]
      simp

/-- No syntactically valid configuration loses a reading at the bound
check. Every decimal in the permitted domain has exactly one value. -/
theorem Wire.Valid.total (ok : Wire.Valid w) : ∃ q, w.Represents q := by
  obtain ⟨bound,zero⟩ := decimalBound w.digits w.one ok.2
  have factor := exactScale ok
  have fits : w.scale < 1001 := by
    apply Nat.lt_of_mul_lt_mul_right (a := 10 ^ w.digits.length)
    rw [factor]
    cases b : w.one
    · simp only [Bool.false_eq_true, ite_false]
      omega
    · rw [zero b]
      simp
      omega
  exact ⟨⟨w.scale,fits⟩,ok,factor⟩

def parse (s : String) := (Grammar.parse Grammar.qvalue s).filterMap Wire.read

theorem parse_iff : q ∈ parse s ↔ Reads s q := by
  simp [parse, Reads, Syntax, Grammar.parse_iff, Wire.read_iff]

def weight (s : String) := (Grammar.parse Grammar.weight s).filterMap Wire.read

theorem weight_iff : q ∈ weight s ↔ Weight s q := by
  simp [weight, Weight, Grammar.parse_iff, Wire.read_iff]

def effective (q : Option Quality) : Quality := q.getD 1000

theorem effective_iff : effective p = q ↔ Effective p q := by
  cases p <;> simp [effective, Effective, eq_comm]

def acceptable (q : Quality) := q != 0

theorem acceptable_iff : acceptable q ↔ Acceptable q := by
  simp [acceptable, Acceptable]

def preferred (p q : Quality) := decide (p > q)

theorem preferred_iff : preferred p q ↔ Preferred p q := by
  simp [preferred, Preferred, Fin.lt_def]

end Http.Quality
