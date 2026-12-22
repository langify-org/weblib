import Http.Version
import HttpLean.Date

/-! RFC 9110 §§2.5 and 6.2. A finite list represents the actual set
of versions this participant implements, in no particular order. -/
namespace Http.Version

def parse (s : String) := Grammar.parse Grammar.version s

theorem parse_iff : v ∈ parse s ↔ Syntax s v := Grammar.parse_iff

def valid (v : Version) := decide (v.major < 10 ∧ v.minor < 10)

theorem valid_iff : valid v ↔ Valid v := decide_eq_true_iff

def identify (major : Nat) (minor : Option Nat) : Option Version :=
  let v : Version := ⟨major,minor.getD 0⟩
  checked v.valid v

theorem identify_iff : identify n m = some v ↔ Identifies n m v := by
  cases m <;> cases v <;> simp [identify, checked_iff, valid_iff, Identifies] <;> grind

def before (a b : Version) := a.major < b.major || (a.major == b.major && a.minor < b.minor)

theorem before_iff : before a b ↔ Before a b := by simp [before, Before]

def maySend (vs : List Version) (v : Version) := v.valid && vs.contains v

theorem maySend_iff : maySend vs v ↔ MaySend vs v := by simp [maySend, MaySend, valid_iff]

def eligible (vs : List Version) (bound : Option Nat) (v : Version) :=
  v.maySend vs && bound.all (v.major ≤ ·)

theorem eligible_iff : eligible vs b v ↔ Eligible vs b v := by
  simp [eligible, Eligible, maySend_iff, Option.all_eq_true]

def preferred (vs : List Version) (bound : Option Nat) (v : Version) :=
  v.eligible vs bound && !vs.any (fun u => u.eligible vs bound && v.before u)

theorem preferred_iff : preferred vs b v ↔ Preferred vs b v := by
  simp [preferred, Preferred, ← Bool.not_eq_true, eligible_iff, before_iff]
  unfold Eligible MaySend
  grind

def select (vs : List Version) (b : Option Nat) := vs.find? (preferred vs b)

theorem select_iff : select vs b = some v ↔ Preferred vs b v := by
  constructor
  · exact fun h => preferred_iff.mp (List.find?_some h)
  · intro h
    have mem := h.1.1.2
    cases e : select vs b with
    | none =>
      have bad := List.find?_eq_none.mp e v mem
      rw [preferred_iff.mpr h] at bad
      contradiction
    | some u =>
      exact congrArg some ((preferred_iff.mp (List.find?_some e)).unique h)

def workaround (vs : List Version) (b : Option Nat) (history : History) (v : Version) :=
  v.eligible vs b && (select vs b).any v.before &&
    history.normalAttempts > 0 && (history.brokenByStatus || history.brokenByHeaders)

theorem workaround_iff : workaround vs b h v ↔ Workaround vs b h v := by
  simp [workaround, Workaround, Option.any_eq_true, eligible_iff, select_iff, before_iff, and_assoc]

def fallback (vs : List Version) (received use : Version) :=
  received.valid && use.maySend vs && use.major == received.major && use.minor < received.minor &&
    vs.all fun v => !v.valid || v.major != received.major || v.minor ≤ use.minor

theorem fallback_iff : fallback vs r u ↔ Fallback vs r u := by
  simp [fallback, Fallback, ← Bool.not_eq_true, valid_iff, maySend_iff, and_assoc]
  unfold MaySend
  grind

def carried (v : Version) : Option ControlLocation :=
  if v.major ≤ 1 then some .firstLine else checked (v.major ≤ 3) .pseudoFields

theorem carried_iff : carried v = some p ↔ Carried v p := by
  unfold carried
  cases p <;> split <;> simp [Carried, checked_iff] <;> omega

def evolves (old next : Version) (change : Change) : Bool :=
  old.valid && next.valid &&
    match change with
    | .incompatibleSyntax => next.major == old.major + 1
    | .capabilities => next == {old with minor := old.minor + 1}
    | .extension => next == old

theorem evolves_iff : evolves old next c ↔ Evolves old next c := by
  cases old; cases next; cases c <;> simp [evolves, Evolves, valid_iff, and_assoc]

end Http.Version
