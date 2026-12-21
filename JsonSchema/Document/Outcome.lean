import JsonSchema.Document.References

namespace JsonSchema.Draft202012

/-- Locations relative to one instance. Children start a fresh scope. -/
inductive Location where
  | property (name : String)
  | item (index : Nat)
  deriving DecidableEq, BEq

/-- Only successful evaluations contribute coverage for §11.
Lists represent sets by membership. Alternative branches retain multiplicity. -/
inductive Outcome where
  | invalid
  | valid (covered : List Location)

namespace Outcome

def success : Outcome → Bool
  | .invalid => false
  | .valid _ => true

def coverage : Outcome → List Location
  | .invalid => []
  | .valid xs => xs

def assertion (b : Bool) : Outcome := if b then .valid [] else .invalid

def combine (accept : Nat → Bool) (rs : List Outcome) : Outcome :=
  if accept (rs.countP success) then .valid (rs.flatMap coverage) else .invalid

def all (rs : List Outcome) : Outcome := combine (· == rs.length) rs
def any (rs : List Outcome) : Outcome := combine (· > 0) rs
def one (rs : List Outcome) : Outcome := combine (· == 1) rs

/-- A child evaluation covers its position here. Its own positions stay local. -/
def atChild (pos : Location) (r : Outcome) : Outcome :=
  if r.success then .valid [pos] else .invalid

theorem covered_iff {pos : Location} :
    pos ∈ (combine accept rs).coverage ↔
      accept (rs.countP success) ∧ ∃ r ∈ rs, pos ∈ r.coverage := by
  unfold combine
  split <;> simp [coverage, *]

theorem failed_branch : any (.invalid :: rs) = any rs := by
  simp [any, combine, success, coverage]

theorem twice (xs : List Location) : one [.valid xs, .valid xs] = .invalid := by rfl

theorem child_scope (p : Location) (inner : List Location) :
    (atChild p (.valid inner)).coverage = [p] := rfl

end Outcome

/-- A missing reference or a bound on evaluation is never a negative answer. -/
inductive Problem where
  | depth
  | unresolved (uri : String)
  | collision
  | invalidId
  | unknownFormat (name : String)

abbrev Evaluation := Except Problem Outcome

/-- One external interpretation of URI references and unanchored ECMA-262
search. The primitive assertion evaluator must satisfy the existing contract. -/
structure Environment where
  resolve : Resolve
  search : String → String → Bool
  test : Schema → Value → Bool
  correct : Conforms test
  format : String → Value → Option Bool := fun _ _ => none
  external : Index := []

end JsonSchema.Draft202012
