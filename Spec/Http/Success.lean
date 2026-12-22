import Http.Status
import Http.Actions
import Http.Length

/-!
# Successful responses (RFC 9110, June 2022, §§15.3–15.3.7, 15.4.5)

The comparison with a hypothetical 200 in this module concerns field
presence. Field-specific constraints on values still apply. Range units
supply the relation between a selected representation and each part.
-/
namespace Http.Status

/-- The same six fields are required conditionally by 206 and 304. -/
def common := ["date","cache-control","etag","expires","content-location","vary"]

/-- Compare required names, not field interleaving or serialized lengths.
A definition can classify extension fields as representation metadata. -/
def Requires (representation : String → Bool) (code : Nat) (ifRange : Bool)
    (full sent : Fields) : Prop :=
  ∀ f ∈ full, ((code = 206 ∨ code = 304) ∧ Names f.name common ∨
    (code = 206 ∧ ifRange = false ∧ representation f.name.toLower)) →
      ∃ g ∈ sent, SameName f.name g.name

/-- The exceptions are additional required fields on 206, and metadata
guiding cache updates on 304. -/
def Minimal (representation required guides : String → Bool)
    (code : Nat) (ifRange : Bool) (sent : Fields) : Prop :=
  ∀ f ∈ sent, representation f.name.toLower → ¬ Names f.name common →
    (code = 206 → ifRange → required f.name.toLower) ∧
    (code = 304 → guides f.name.toLower)

namespace Success

inductive Meaning where
  | target | metadata | result | action | options | echo | tunnel
  deriving Repr, DecidableEq

def Ok : Method.Purpose → Meaning → Prop
  | .retrieve, m => m = .target
  | .metadata, m => m = .metadata
  | .process, m => m = .result
  | .replace, m | .remove, m => m = .action
  | .options, m => m = .options
  | .reflect, m => m = .echo
  | .tunnel, m => m = .tunnel

def ExpectedContent (method : String) (explicitZero : Bool) (content : Option Octets) : Prop :=
  ((method = "CONNECT" ∨ method = "HEAD") ∧ content = none) ∨
    (method ≠ "CONNECT" ∧ method ≠ "HEAD" ∧
      ∃ bytes, content = some bytes ∧ (bytes = [] ↔ explicitZero))

def NoContentAdvice (preference : Bool) (code : Nat) : Prop := preference → code = 204

/-- Available validators are projected from the selected representation.
Preference for a strong tag and modification date is checked separately
from the general recommendation to send the available fields. -/
def Validators (method : String) (available sent : Fields) : Prop :=
  method ∈ ["GET","HEAD"] → ∀ v ∈ available,
    ∃ f ∈ sent, SameName f.name v.name ∧ f.value = v.value

def PreferredPair (strong : Field → Bool) (sent : Fields) : Prop :=
  (∃ f ∈ sent, SameName f.name "etag" ∧ strong f) ∧
  ∃ f ∈ sent, SameName f.name "last-modified"

def Current (after : Representation) (reflects : Representation → Field → Bool)
    (validators : Fields) : Prop := ∀ v ∈ validators, reflects after v

/-- The primary resource is identified by Location when present.
Without that field it is the request target. -/
def Created (target : Uri.Components) (location : Option Uri.Components)
    (new : List Uri.Components) (primary : Uri.Components) : Prop :=
  primary ∈ new ∧ (location = some primary ∨ (location = none ∧ primary = target))

theorem Created.nonempty (h : Created t l created p) : created ≠ [] :=
  List.ne_nil_of_mem h.1

def Accepted (accepted complete : Bool) (laterStatus : Option Nat) : Prop :=
  accepted ∧ complete = false ∧ laterStatus = none

def Monitor (describes points embeds estimate : Bool) : Prop :=
  describes ∧ (points ∨ embeds) ∧ estimate

def NonAuthoritative (proxy : Bool) (source : Nat) (before after : Octets) : Prop :=
  proxy ∧ source = 200 ∧ before ≠ after

/-- A 204 leaves the active document in place and applies new metadata;
a 205 requests a reset to the initial view. -/
def View (code : Nat) (initial active : α) (updates applied : Fields) (out : α) : Prop :=
  (code = 204 ∧ out = active ∧ applied = updates) ∨ (code = 205 ∧ out = initial)

structure Part where
  unit : String
  descriptor : String
  data : Octets
  deriving Repr, DecidableEq

/-- Parts need not exhaust the requested ranges. The unit-specific
predicate also covers a coalesced part. Wire length includes multipart
overhead and is checked against the actual transmitted content. -/
def Partial (requested : Bool) (selected : Representation)
    (partOf : Representation → Part → Bool) (parts : List Part)
    (content : Octets) (length : Option String) : Prop :=
  requested ∧ parts ≠ [] ∧ (∀ p ∈ parts, partOf selected p) ∧
    ContentLength.Context.Response ⟨"GET",206,some selected.data.length,content.length⟩ length

def Inspected (readType : Bool) (parts : List Part) (observed : List String) : Prop :=
  readType ∧ observed = parts.map Part.descriptor

end Success
end Http.Status
