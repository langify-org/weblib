import Http.Date

/-!
# HTTP versions (RFC 9110, June 2022, §§2.5, 6.2)

Numbers describe the sender's capabilities. The transport determines
whether the version is explicit or inferred. Keep conformance, negotiation
advice and the client workaround for a broken peer separate.
-/
namespace Http

structure Version where
  major : Nat
  minor : Nat := 0
  deriving Repr, DecidableEq

def Grammar.version : Grammar.Rule Version :=
  ((left (decimal 1) (char '.')).pair (decimal 1)).map fun (a,b) => ⟨a,b⟩

namespace Version

def Syntax (s : String) (v : Version) : Prop := Grammar.Reads Grammar.version s v

def Valid (v : Version) : Prop := v.major < 10 ∧ v.minor < 10

/-- Omission implies minor zero on a protocol that has no minor versions. -/
def Identifies (major : Nat) (minor : Option Nat) (v : Version) : Prop :=
  v.Valid ∧ major = v.major ∧
    ((minor = none ∧ v.minor = 0) ∨ minor = some v.minor)

def Before (a b : Version) : Prop :=
  a.major < b.major ∨ (a.major = b.major ∧ a.minor < b.minor)

def MaySend (supported : List Version) (v : Version) : Prop :=
  v.Valid ∧ v ∈ supported

/-- Request upper bound comes from known server support, response
upper bound from the received request. -/
def Eligible (supported : List Version) (bound : Option Nat) (v : Version) : Prop :=
  v.MaySend supported ∧ ∀ m, bound = some m → v.major ≤ m

def Preferred (supported : List Version) (bound : Option Nat) (v : Version) : Prop :=
  v.Eligible supported bound ∧
    ∀ u, u.Eligible supported bound → ¬ v.Before u

theorem Preferred.unique (a : Preferred vs bound x) (b : Preferred vs bound y) : x = y := by
  have p := a.2 y b.1
  have q := b.2 x a.1
  unfold Before at p q
  cases x; cases y
  simp_all
  omega

inductive Change where
  | incompatibleSyntax | capabilities | extension
  deriving Repr, DecidableEq

/-- §2.5. Incompatible wire syntax requires a major increment.
Defined extension points permit additions at the existing version. -/
def Evolves (old next : Version) (change : Change) : Prop :=
  old.Valid ∧ next.Valid ∧
    match change with
    | .incompatibleSyntax => next.major = old.major + 1
    | .capabilities => next.major = old.major ∧ next.minor = old.minor + 1
    | .extension => next = old

structure History where
  normalAttempts : Nat
  brokenByStatus : Bool
  brokenByHeaders : Bool
  deriving Repr, DecidableEq

def Workaround (supported : List Version) (bound : Option Nat) (history : History)
    (v : Version) : Prop :=
  v.Eligible supported bound ∧
  (∃ u, u.Preferred supported bound ∧ v.Before u) ∧
  0 < history.normalAttempts ∧ (history.brokenByStatus ∨ history.brokenByHeaders)

/-- Receiving an unrecognized higher minor version within an implemented
major. This is the recommended interpretation in that case only. -/
def Fallback (supported : List Version) (received use : Version) : Prop :=
  received.Valid ∧ use.MaySend supported ∧ use.major = received.major ∧
  use.minor < received.minor ∧
  ∀ v : Version, v.MaySend supported → v.major = received.major → v.minor ≤ use.minor

inductive ControlLocation where
  | firstLine | pseudoFields
  deriving Repr, DecidableEq

def Carried (version : Version) (place : ControlLocation) : Prop :=
  (version.major ≤ 1 ∧ place = .firstLine) ∨
    ((version.major = 2 ∨ version.major = 3) ∧ place = .pseudoFields)

end Version
end Http
