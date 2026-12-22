import Http.Tunnel

/-!
# OPTIONS, TRACE, Max-Forwards and Allow (RFC 9110, June 2022,
§§7.6.2, 9.3.6–8 and 10.2.1)

The TRACE reflection is a message, before a version-specific serialization.
Disallow sensitive request data independently of response sanitization.
-/
namespace Http

namespace Allow

def Syntax (role : ListRole) (raw : String) (methods : List String) :=
  ListOf role {} Grammar.token raw methods

/-- Method names are case-sensitive. The set is the one applicable
to this resource when the server evaluates this request. -/
def Advertises (now : List String) (fs : Fields) : Prop :=
  ∃ raw sent, Combines (fun _ => true) true " " "allow" fs (.combined raw) ∧
    Syntax .sender raw sent ∧ ∀ method, method ∈ sent ↔ method ∈ now

def Response (now : List String) (status : Nat) (fs : Fields) :=
  (status ≠ 405 ∧ Selects "allow" fs []) ∨ Advertises now fs

def Forwards (received sent : Fields) : Prop :=
  ∀ vs, Selects "allow" received vs ↔ Selects "allow" sent vs

end Allow

namespace MaxForwards

def Syntax (s : String) (n : Nat) := Abnf.Decimal.Represents s n

inductive Step where
  | respond
  | pass (field : Option Nat)
  deriving Repr, DecidableEq

/-- Off these two methods this implementation exercises the permission
to ignore the field and relays it unchanged. Never invent a field. -/
def Advances (method : String) (limit : Nat) (input : Option Nat) (out : Step) : Prop :=
  if method = "OPTIONS" ∨ method = "TRACE" then
    match input with
    | none => out = .pass none
    | some 0 => out = .respond
    | some (n+1) => out = .pass (some (min n limit))
  else out = .pass input

theorem Advances.decreases (h : Advances method limit (some n) (.pass (some k)))
    (applicable : method = "OPTIONS" ∨ method = "TRACE") : k < n ∧ k ≤ limit := by
  cases n <;> simp [Advances, applicable] at h
  omega

theorem Advances.not_invented (h : Advances m cap none step) : step = .pass none := by
  simpa [Advances] using h

end MaxForwards

inductive OptionsScope where
  | server
  | resource (uri : Uri.Components)
  deriving Repr, DecidableEq

def OptionsTarget (target : RequestTarget) : OptionsScope → Prop
  | .server => target = .server
  | .resource uri => target = .ordinary uri ∧ RequestTarget.Allowed "OPTIONS" target

def OptionsAdvice (applicable : List String) (headers : Fields) : Prop :=
  ∀ name ∈ applicable, ∃ f ∈ headers, SameName name f.name

/-- OPTIONS content requires a valid Content-Type, including when the
representation is explicitly present but empty. CONNECT and TRACE do
not permit request content. Other methods have separate advice. -/
def RequestContent (method : String) (data : Option Octets) (intended : Option MediaType)
    (rules : ParameterRules) (fs : Fields) : Prop :=
  ((method = "CONNECT" ∨ method = "TRACE") → data = none) ∧
  (method = "OPTIONS" → data.isSome → intended.isSome ∧ SendsType rules true intended fs)

namespace Trace

def Final (origin : Bool) (remaining : Option Nat) : Prop := origin ∨ remaining = some 0

def Producer (sensitive : Field → Bool) (message : Message) : Prop :=
  message.content = none ∧
    ∀ f ∈ message.sections.headers ++ message.sections.trailers, sensitive f = false

/-- Recommended projection on the last hop. In particular, keep Via
in order when it is safe. -/
def Reflects (likely : Field → Bool) (input : Message) (status : Nat) (report : Message) : Prop :=
  status = 200 ∧ report.version = input.version ∧ report.control = input.control ∧
  report.content = input.content ∧
  report.sections.headers = input.sections.headers.filter (fun f => !likely f) ∧
  report.sections.trailers = input.sections.trailers.filter (fun f => !likely f)

theorem Reflects.redacted (h : Reflects likely i s r)
    (mem : f ∈ r.sections.headers ++ r.sections.trailers) : likely f = false := by
  rw [h.2.2.2.2.1,h.2.2.2.2.2,List.mem_append] at mem
  rcases mem with a|b
  · simpa using (List.mem_filter.mp a).2
  · simpa using (List.mem_filter.mp b).2

end Trace
end Http
