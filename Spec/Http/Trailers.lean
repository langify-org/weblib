import Http.Message

/-! RFC 9110 §§6.5–6.6.2, 10.1.4. A field definition supplies what
the sender knows, whether early processing is needed, its multiplicity
and any explicitly specified safe merge. Names are looked up in lowercase. -/
namespace Http

structure TrailerRules where
  understands : String → Bool
  permitted : String → Bool
  early : String → Bool
  repeated : String → Bool
  lists : ListFields
  essential : String → Bool
  merge : String → Option (Fields → Field → Fields)

namespace TrailerRules

def Defined (r : TrailerRules) (name : String) : Prop :=
  r.repeated name.toLower → canCombine r.lists name

def Allowed (r : TrailerRules) (name : String) : Prop :=
  r.understands name.toLower ∧ r.permitted name.toLower ∧ r.early name.toLower = false

/-- A present but empty trailer section still needs framing support. -/
def Producer (r : TrailerRules) (supported explicitFrame : Bool) (ts : Option Fields) : Prop :=
  ∀ fs, ts = some fs → supported ∧ explicitFrame ∧
    ∀ f ∈ fs, r.Allowed f.name ∧ r.Defined f.name ∧ Field.Syntax f ∧
      (∀ vs, Selects f.name fs vs → 1 < vs.length → r.repeated f.name.toLower)

def Preferred (r : TrailerRules) (ts : Fields) : Prop :=
  ∀ f ∈ ts, r.essential f.name.toLower = false

/-- No special merge is inferred from the ordinary list syntax.
A recipient may discard a trailer or keep it in a separate section. -/
inductive Action where
  | discard | retain | merge
  deriving Repr, DecidableEq

inductive Applies (r : TrailerRules) (s : Sections) (f : Field) : Action → Sections → Prop where
  | discard : Applies r s f .discard s
  | retain : Applies r s f .retain {s with trailers := s.trailers ++ [f]}
  | merge : r.Allowed f.name → r.merge f.name.toLower = some combine →
      Applies r s f .merge {s with headers := combine s.headers f}

inductive Processes (r : TrailerRules) (choose : Field → Action) :
    Sections → Fields → Sections → Prop where
  | nil : Processes r choose s [] s
  | cons : Applies r s f (choose f) mid → Processes r choose mid fs out →
      Processes r choose s (f :: fs) out

theorem Processes.separate (r : TrailerRules) (s : Sections) (ts : Fields) :
    r.Processes (fun _ => .retain) s ts {s with trailers := s.trailers ++ ts} := by
  induction ts generalizing s with
  | nil => simp; exact .nil
  | cons f fs ih =>
    apply Processes.cons Applies.retain
    simpa using ih {s with trailers := s.trailers ++ [f]}

end TrailerRules

def TrailerNames (role : ListRole) (raw : String) (names : List String) : Prop :=
  ListOf role {} Grammar.token raw names

/-- A sender can advertise a superset. The anticipated names are
distinct from what happens to arrive at the end of the transfer. -/
def Advertises (headers : Fields) (planned : List String) : Prop :=
  planned ≠ [] → ∃ raw names,
    Combines (fun _ => true) true " " "trailer" headers (.combined raw) ∧
    ListOf .sender {} Grammar.token raw names ∧
    ∀ name ∈ planned, ∃ n ∈ names, SameName n name

/-- A willingness to preserve trailers is a commitment for every
downstream recipient. It says nothing about processing a given field. -/
def AcceptsTrailers (advertised here : Bool) (downstream : List Bool) : Prop :=
  advertised → here ∧ ∀ willing ∈ downstream, willing = true

end Http
