import Http.Representation

/-!
# Content-Location (RFC 9110, June 2022, §8.7)

Use the actual request target as base. The interpretation below takes
resolved URI comparison keys (the caller chooses a §4.2.3 comparison).
Shared ownership is external evidence. The original target is immutable.
-/
namespace Http.ContentLocation

def Syntax (s : String) : Prop := Uri.Absolute s ∨ ∃ c, PartialUri s c

def Resolves (target raw : String) (uri : Uri.Components) : Prop :=
  Syntax raw ∧ Uri.Resolves target raw uri

theorem Resolves.unique (a : Resolves t s u) (b : Resolves t s v) : u = v :=
  a.2.unique b.2

/-- The claim compares the enclosed representation to the one a GET
at the identified URI would have returned at message origination. -/
def Corresponds (time : Timestamp) (uri : Uri.Components) (r : Representation)
    (get : Timestamp → Uri.Components → Option (Nat × Representation)) : Prop :=
  get time uri = some (200,r)

inductive Meaning where
  | current | negotiated | created | report
  deriving Repr, DecidableEq

structure Context where
  method : String
  status : Nat
  stateChanging : Bool
  target : Uri.Components
  location : Option Uri.Components
  deriving Repr, DecidableEq

def Context.Interprets (c : Context) (uri : Uri.Components) (meaning : Meaning) : Prop :=
  Successful c.status ∧
    if uri = c.target then meaning = .current
    else if c.method = "GET" ∨ c.method = "HEAD" then meaning = .negotiated
    else if c.status = 201 ∧ c.stateChanging ∧ c.location = some uri then meaning = .created
    else meaning = .report

def Context.Trust (c : Context) (uri : Uri.Components) (sameOwner : Bool) : Prop :=
  Successful c.status ∧ (uri ≠ c.target → sameOwner)

theorem Context.Trust.other {c : Context} (h : c.Trust uri same) (diff : uri ≠ c.target) :
    same := h.2 diff

/-- A request conveys the source prior to modification. At the origin,
metadata retained verbatim excludes the field. A separate history may
retain the link. The semantics value includes target and operation. -/
structure Update (α : Type) where
  semantics : α
  metadata : Fields
  history : Option Uri.Components
  deriving Repr, DecidableEq

def Transient (before : α) (metadata : Fields) (source : Uri.Components) (saveSource : Bool)
    (out : Update α) : Prop :=
  out.semantics = before ∧
  out.metadata = metadata.filter (fun f => f.name.toLower != "content-location".toLower) ∧
  ((saveSource ∧ out.history = some source) ∨ (saveSource = false ∧ out.history = none))

theorem Transient.no_retarget (h : Transient before fs uri keep out) :
    out.semantics = before := h.1

theorem Transient.not_saved (h : Transient before fs uri keep out) (m : f ∈ out.metadata) :
    ¬ SameName f.name "content-location" := by
  rw [h.2.1] at m
  have neq := (List.mem_filter.mp m).2
  exact bne_iff_ne.mp neq

end Http.ContentLocation
