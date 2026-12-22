import Http.Routing

/-!
# Expect (RFC 9110, June 2022, §10.1.1)

A snapshot separates header completion, framing evidence, arrival of
the first content octet and a decision based on the head alone. The
server obligations below apply at that snapshot. A final status and
a subsequent closed connection belong to a separate completion trace.
IETF RFC 9110. See THIRD_PARTY_NOTICES.md.
-/
namespace Http

structure Expectation where
  name : String
  arguments : Option (ParameterValue × Parameters)
  deriving Repr, DecidableEq

def Grammar.expectation : Grammar.Rule Expectation :=
  (token.pair (opt (right (char '=') (value.pair parameters)))).map (fun (n,a) => ⟨n,a⟩)

def FinalStatus (code : Nat) : Prop := 200 ≤ code ∧ code < 600

namespace Expect

def Syntax (role : ListRole) (s : String) := ListOf role {} Grammar.expectation s

def Continue (e : Expectation) : Prop :=
  SameName e.name "100-continue" ∧ e.arguments = none

def Asked (xs : List Expectation) : Prop := ∃ e ∈ xs, Continue e

/-- Permission from an unsupported extension. A server can also fail a
known expectation if some server on the inbound chain cannot meet it. -/
def Unknown (xs : List Expectation) : Prop := ∃ e ∈ xs, ¬ Continue e

inductive Wait where
  | immediately | upTo (time : Nat) | indefinitely
  deriving Repr, DecidableEq

def Client (hasContent : Bool) (xs : List Expectation) (wait : Wait) : Prop :=
  (Asked xs → hasContent) ∧ (wait ≠ .immediately → Asked xs)

def Bounded (wait : Wait) : Prop := wait ≠ .indefinitely

def Repeat (xs : List Expectation) (code : Nat) (next : Option (List Expectation)) : Prop :=
  Asked xs → code = 417 → ∃ ys, next = some ys ∧ ¬Asked ys

def Effective (version : Version) (xs : List Expectation) : Prop :=
  ¬version.Before ⟨1,1⟩ ∧ Asked xs

structure Head where
  version : Version
  complete : Bool
  expectations : List Expectation
  indicatesContent : Bool
  someReceived : Bool
  determined : Option Nat
  deriving Repr, DecidableEq

def Head.Triggered (h : Head) : Prop :=
  h.complete ∧ Effective h.version h.expectations ∧ h.indicatesContent

def Head.Omission (h : Head) : Prop := h.someReceived ∨ h.indicatesContent = false

inductive OriginStep where
  | send100
  | sendFinal (code : Nat)
  | omit100
  | waitForContent
  deriving Repr, DecidableEq

def Head.Origin (h : Head) (step : OriginStep) : Prop :=
  h.Triggered → step = .send100 ∨
    (∃ n, h.determined = some n ∧ FinalStatus n ∧ step = .sendFinal n) ∨
    (h.Omission ∧ step = .omit100)

theorem Head.Origin.no_wait (r : Head.Origin h step) (t : h.Triggered) :
    step ≠ .waitForContent := by
  specialize r t
  grind

/-- Forwarding here means sending the request-line and processed header
section, without waiting to read the body. An extra 100 for a legacy
next hop does not relieve the proxy of forwarding. -/
inductive ProxyStep where
  | sendFinal (code : Nat)
  | forward (alsoContinue : Bool)
  | waitForContent
  deriving Repr, DecidableEq

def Head.Proxy (h : Head) (legacy : Bool) (step : ProxyStep) : Prop :=
  h.Triggered →
    (∃ n, h.determined = some n ∧ FinalStatus n ∧ step = .sendFinal n) ∨
    step = .forward false ∨ (legacy ∧ step = .forward true)

/-- Terminated traces only. A 100 followed by premature closure is
distinguishable from failure to provide a final response after processing. -/
def Completion (previous : List Nat) (processed premature : Bool) (final : Option Nat) : Prop :=
  100 ∈ previous → processed → premature = false → ∃ n, final = some n ∧ FinalStatus n

inductive Intent where
  | close | readRemaining
  deriving Repr, DecidableEq

def EarlyAdvice (final : Nat) (allRead : Bool) (notice : Option Intent) : Prop :=
  FinalStatus final → allRead = false → notice.isSome

end Expect
end Http
