import Http.ContentLocation

/-!
# Method semantics (RFC 9110, June 2022, §§3.1, 9.1–2, 9.3.1–5)

The intended resource effect is a projection. Logs, timestamps, response
codes, simultaneous writes and side effects on other resources do not
participate in the equality of two intended effects. Application-specific
extensions provide their own properties and caching rules.
-/
namespace Http.Method

inductive Purpose where
  | retrieve | metadata | process | replace | remove | tunnel | options | reflect
  deriving Repr, DecidableEq

def Purpose.name : Purpose → String
  | .retrieve => "GET" | .metadata => "HEAD" | .process => "POST" | .replace => "PUT"
  | .remove => "DELETE" | .tunnel => "CONNECT" | .options => "OPTIONS" | .reflect => "TRACE"

/-- Recognition of a *standard* method is independent of the target. -/
def Standard (s : String) (p : Purpose) : Prop := s = p.name

def GeneralPurpose (implemented : List String) : Prop :=
  "GET" ∈ implemented ∧ "HEAD" ∈ implemented

def Registered (registry : List String) (name : String) : Prop := name ∈ registry

/-- Apply a specialization only within the possibilities licensed by the
method. Parameters in a URI cannot silently substitute a different action. -/
def Specializes (allows : α → Prop) (possible : List α) : Prop :=
  ∀ action ∈ possible, allows action

inductive Support where
  | unknown | unavailable | forbidden | permitted
  deriving Repr, DecidableEq

def Access (known implemented allowed : List String) (name : String) : Support → Prop
  | .unknown => name ∉ known
  | .unavailable => name ∈ known ∧ name ∉ implemented
  | .forbidden => name ∈ known ∧ name ∈ implemented ∧ name ∉ allowed
  | .permitted => name ∈ known ∧ name ∈ implemented ∧ name ∈ allowed

def Suggested (support : Support) (status : Option Nat) : Prop :=
  match support with
  | .unknown | .unavailable => status = some 501
  | .forbidden => status = some 405
  | .permitted => status = none

def Safe (p : Purpose) : Prop :=
  p = .retrieve ∨ p = .metadata ∨ p = .options ∨ p = .reflect

def Idempotent (p : Purpose) : Prop := Safe p ∨ p = .replace ∨ p = .remove

def ReadOnly (effect : α → α) : Prop := ∀ s, effect s = s

def Stable (effect : α → α) : Prop := ∀ s, effect (effect s) = effect s

theorem ReadOnly.stable {effect : α → α} (h : ReadOnly effect) : Stable effect :=
  fun s => h (effect s)

def repeatEffect (effect : α → α) : Nat → α → α
  | 0 => id
  | n+1 => fun s => effect (repeatEffect effect n s)

theorem Stable.repeat {effect : α → α} (h : Stable effect) (s : α) (n : Nat) :
    repeatEffect effect (n+1) s = effect s := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg effect ih).trans (h s)

/-- The intended association after a completed, full action. The
representation supplied here is the desired *state*. Its storage
encoding, if any, is independent of this association. -/
def Effect (p : Purpose) (desired : α) (process : α → Option α → Option α)
    (before after : Option α) : Prop :=
  match p with
  | .replace => after = some desired
  | .remove => after = none
  | .process => after = process desired before
  | _ => after = before

theorem Effect.safe (safe : Safe p) (h : Effect p d f before after) : after = before := by
  rcases safe with rfl|rfl|rfl|rfl <;> exact h

theorem Effect.idempotent (idem : Idempotent p)
    (one : Effect p d f s t) (two : Effect p d f t u) : u = t := by
  rcases idem with safe|rfl|rfl
  · exact two.safe safe
  · exact (show u = some d from two).trans (show t = some d from one).symm
  · exact (show u = none from two).trans (show t = none from one).symm

def ActionAllowed (safe unsafeAction enabled : Bool) : Prop :=
  safe → unsafeAction → enabled = false

def Presentation (safe presented distinguishes warned : Bool) : Prop :=
  presented → distinguishes ∧ (safe = false → warned)

/-- An automatic retry after a communication failure without a readable
answer. Evidence of real idempotence concerns this particular request.
Knowing it was not applied is a separate client exception. -/
structure Retry where
  proxy : Bool
  methodIdempotent : Bool
  requestIdempotent : Bool
  notApplied : Bool
  failedRetry : Bool
  deriving Repr, DecidableEq

def Retry.Permitted (x : Retry) : Prop :=
  x.proxy → x.methodIdempotent ∨ x.requestIdempotent

def Retry.Advisable (x : Retry) : Prop :=
  x.failedRetry = false ∧ (x.methodIdempotent ∨ x.requestIdempotent ∨ x.notApplied)

def Retry.Automatic (x : Retry) (failed responseRead : Bool) : Prop :=
  failed ∧ responseRead = false ∧ x.Permitted ∧ x.Advisable

theorem Retry.Automatic.no_repeat {x : Retry} (h : x.Automatic f r) : x.failedRetry = false :=
  h.2.2.2.1

/-- Methods defined here. Additional RFC 9111 constraints on storage and
reuse, including freshness, validation and Cache-Control, are inputs. -/
structure Cache where
  enabled : Bool
  storageRules : Bool
  reuseRules : Bool
  explicitFreshness : Bool
  target : Uri.Components
  contentLocation : Option Uri.Components
  deriving Repr, DecidableEq

def Cacheable (p : Purpose) : Prop := p = .retrieve ∨ p = .metadata ∨ p = .process

def Cache.Store (c : Cache) (p : Purpose) : Prop :=
  c.enabled ∧ c.storageRules ∧ Cacheable p ∧
    (p = .process → c.explicitFreshness ∧ c.contentLocation = some c.target)

def Cache.Reuse (c : Cache) (stored : Purpose) (method : String) (uri : Uri.Components) : Prop :=
  c.Store stored ∧ c.reuseRules ∧ uri = c.target ∧
    (method = "HEAD" ∨ (method = "GET" ∧ stored ≠ .metadata))

theorem Cache.Reuse.not_post {c : Cache} (h : c.Reuse p m u) : m ≠ "POST" := by
  rcases h.2.2.2 with rfl | ⟨rfl,_⟩ <;> decide +kernel

/-- The required effect of successful PUT and DELETE on the target's
entries. Other invalidations are governed by the separate cache rules. -/
def Invalidates (p : Purpose) (status : Nat) (target key : Uri.Components) : Prop :=
  (p = .replace ∨ p = .remove) ∧ Successful status ∧ target = key

def ExtensionCache (allows details : Bool) : Prop := allows ∧ details

end Http.Method
