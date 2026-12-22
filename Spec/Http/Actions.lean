import Http.Method

/-!
# Retrieval and resource changes (RFC 9110, June 2022, §§6.4.1, 9.3.1–5)

These judgments describe full actions on the selected representation.
Partial transfers are separate. A completed PUT is observed at the time
of the action, with no assumption about concurrent or later changes.
-/
namespace Http

namespace Retrieval

/-- For GET, HEAD and DELETE, accepting request content cannot
reinterpret the request. Rejection remains possible. -/
def Unchanged (method : String) (before : α) (accepted : Option α) : Prop :=
  method ∈ ["GET","HEAD","DELETE"] → ∀ after, accepted = some after → after = before

def ContentAdvice (method : String) (content direct prior : Bool) : Prop :=
  method ∈ ["GET","HEAD","DELETE"] → content → direct ∧ prior

def PrivateAdvice (method : String) (relies : Bool) : Prop :=
  method ∈ ["GET","HEAD","DELETE"] → relies = false

def Complete (method : String) (selected : Representation) (content : Option Octets) : Prop :=
  (method = "GET" ∧ content = some selected.data) ∨ (method = "HEAD" ∧ content = none)

/-- A field determined only while generating GET data can be omitted.
Compare complete groups in occurrence order, irrespective of the
interleaving of independent names. -/
def HeadAdvice (late : String → Bool) (get head : Fields) : Prop :=
  ∀ f ∈ get ++ head, ∀ xs ys, Selects f.name get xs → Selects f.name head ys →
    ys = xs ∨ (late f.name.toLower ∧ ys = [])

end Retrieval

namespace Post

def Status (status : Nat) : Prop :=
  100 ≤ status ∧ status < 600 ∧ status ≠ 206 ∧ status ≠ 304 ∧ status ≠ 416

/-- A present report is an action-status representation, projected to
the resource links it contains. The primary creation is first. -/
def CreationAdvice (created : List Uri.Components) (status : Nat)
    (location : Option Uri.Components) (report : Option (List Uri.Components)) : Prop :=
  ∀ primary rest, created = primary :: rest → status = 201 ∧ location = some primary ∧
    ∃ links, report = some links ∧ ∀ u ∈ created, u ∈ links

def SeeOther (equivalent : List Uri.Components) (alternative : Option (Nat × Uri.Components)) : Prop :=
  alternative = none ∨ ∃ u ∈ equivalent, alternative = some (303,u)

end Post

namespace Put

/-- Applies when a full PUT has completed successfully. -/
def Completed (existed : Bool) (status : Nat) : Prop :=
  (existed = false ∧ status = 201) ∨ (existed ∧ (status = 200 ∨ status = 204))

inductive Resolution where
  | consistent
  | transform (stored : Representation)
  | reconfigure (accepts : Representation → Bool)
  | error (status : Nat) (explains : Bool)

/-- The predicate is the target's current consistency check. A server
should check before saving and remedy a mismatch or explain rejection. -/
def ConstraintAdvice (accepts : Representation → Bool) (verified : Bool)
    (input : Representation) (resolution : Resolution) : Prop :=
  verified ∧ match resolution with
    | .consistent => accepts input
    | .transform stored => accepts stored
    | .reconfigure new => new input
    | .error s explains => 400 ≤ s ∧ s < 600 ∧ explains

def ErrorSuggestion (typeConstraint : Bool) (status : Nat) : Prop :=
  status = 409 ∨ (typeConstraint ∧ status = 415)

/-- The resource can choose which recognized fields to keep. -/
def StorageAdvice (recognized : String → Bool) (stored : Sections) : Prop :=
  ∀ f ∈ stored.headers ++ stored.trailers, recognized f.name.toLower

/-- Supplied validators are already projected out of the response.
The caller provides which fields reflect the new representation. -/
def Validators (input : Octets) (saved : Representation) (transformed : Bool)
    (reflects : Representation → Field → Bool) (sent : Fields) : Prop :=
  ∀ v ∈ sent, transformed = false ∧ saved.data = input ∧ reflects saved v

theorem Validators.transformed (h : Validators input saved true reflects validators) :
    validators = [] := by
  cases validators with
  | nil => rfl
  | cons v vs => cases (h v (by simp)).1

def TargetAdvice (serverSelects : Bool) (method : String) : Prop :=
  serverSelects → method = "POST"

/-- When the state change is wanted at a different URI the origin
must redirect, not silently apply it elsewhere. The user agent decides
whether to follow. A supplied predicate tests appropriateness. -/
def Redirect (different : Bool) (appropriate : Nat → Bool) (status : Nat) : Prop :=
  different → 300 ≤ status ∧ status < 400 ∧ appropriate status

end Put

namespace Delete

inductive Outcome where
  | pending | done | report
  deriving Repr, DecidableEq

def Advice : Outcome → Nat → Prop
  | .pending, n => n = 202
  | .done, n => n = 204
  | .report, n => n = 200

end Delete
end Http
