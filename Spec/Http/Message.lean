import Http.Version
import Http.Authority

/-!
# HTTP message abstraction (RFC 9110, June 2022, §§3, 6–6.4.2, 7.5)

A message is a finite observation of an unbounded transfer. Content
is the octets after framing and transfer coding have been removed.
No content and present content of zero length are distinct.
-/
namespace Http

abbrev Octets := List UInt8

structure Representation where
  metadata : Fields
  data : Octets
  deriving Repr, DecidableEq

inductive Control where
  | request (method : String) (target : RequestTarget)
  | response (status : Nat) (reason : Option String)
  deriving Repr, DecidableEq

structure Message where
  version : Version
  control : Control
  sections : Sections
  content : Option Octets
  deriving Repr, DecidableEq

/-- Stages are ordered by construction. A completed transfer provides
a sequence of already deframed data chunks, never chunk sizes or trailers. -/
structure Transfer where
  version : Version
  control : Control
  headers : Fields
  chunks : Option (List Octets)
  trailers : Fields
  deriving Repr, DecidableEq

def Assembles (input : Transfer) (m : Message) : Prop :=
  m.version = input.version ∧ m.control = input.control ∧
  m.sections.headers = input.headers ∧ m.sections.trailers = input.trailers ∧
  Option.Rel (fun chunks bytes => chunks.flatten = bytes) input.chunks m.content

/-- State available at the transport boundary, before interpreting content. -/
inductive Framing where
  | length (size : Nat)
  | explicitEnd (seen : Bool)
  | implicitClose
  deriving Repr, DecidableEq

def Framing.Complete (available : Nat) (closed error : Bool) : Framing → Prop
  | .length size => size ≤ available
  | .explicitEnd seen => seen
  | .implicitClose => closed ∧ error = false

/-- §3.3. A request stands alone. Same-connection identity inference
requires both channel security and a dedicated user agent. -/
def CanInferAgent (channel : Channel) (o : Origin) (dedicated : Bool) : Prop :=
  channel.Secured o ∧ dedicated

/-- §3.5. A visible log suffices for required reports. Confirmation
can precede this interaction, or the action can be avoided. -/
def UserChoice (mustReport displayed logged mustConfirm configured confirmed acted : Bool) : Prop :=
  (mustReport → displayed ∨ logged) ∧ (mustConfirm → acted → configured ∨ confirmed)

inductive Role where
  | userAgent | origin | proxy | gateway | tunnel
  deriving Repr, DecidableEq

/-- Which set of requirements applies to each hop. A non-HTTP inbound
hop at a gateway is outside the HTTP interface. A tunnel is a blind relay. -/
def Role.Applies (role : Role) (inbound http : Bool) (governing : Option Role) : Prop :=
  match role with
  | .gateway =>
    (inbound = false ∧ governing = some .origin) ∨
    (inbound ∧ http ∧ governing = some .userAgent) ∨
    (inbound ∧ http = false ∧ governing = none)
  | .tunnel => governing = none
  | r => governing = some r

def BlindRelay (input output : Octets) (bothClosed active : Bool) : Prop :=
  output = input ∧ (active ↔ bothClosed = false)

def CacheUse (role : Role) (enabled stored applicable : Bool) : Prop :=
  role ≠ .tunnel ∧ enabled ∧ stored ∧ applicable

/-- §6.4.1. A successful CONNECT immediately changes the connection.
For 205 the framing still has to delimit a zero-length content stream. -/
inductive PayloadKind where
  | none | stream | tunnel
  deriving Repr, DecidableEq

def Successful (status : Nat) : Prop := 200 ≤ status ∧ status < 300
def Interim (status : Nat) : Prop := 100 ≤ status ∧ status < 200

def NoContent (method : String) (status : Nat) : Prop :=
  method = "HEAD" ∨ Interim status ∨ status = 204 ∨ status = 304 ∨
    (method = "CONNECT" ∧ Successful status)

instance : Decidable (NoContent method status) := by
  unfold NoContent Interim Successful
  infer_instance

def Payload (method : String) (status : Nat) : PayloadKind → Prop
  | .tunnel => method = "CONNECT" ∧ Successful status
  | .none => NoContent method status ∧ ¬(method = "CONNECT" ∧ Successful status)
  | .stream => ¬ NoContent method status

def ResponseContent (method : String) (status : Nat) (content : Option Octets) : Prop :=
  (NoContent method status ∧ content = none) ∨
    (¬NoContent method status ∧ ∃ bytes, content = some bytes ∧ (status = 205 → bytes = []))

theorem ResponseContent.head (h : ResponseContent "HEAD" status data) : data = none :=
  (h.resolve_right fun p => p.1 (.inl rfl)).2

/-- §6.4.2. Components are resolved comparison keys. An assertion
about a different resource still needs external verification. -/
inductive Identified where
  | absent
  | target
  | modified
  | parts
  | claimed (uri : Uri.Components)
  | unidentified
  deriving Repr, DecidableEq

def RequestIdentity (location : Option Uri.Components) : Identified → Prop
  | .claimed c => location = some c
  | .unidentified => location = none
  | _ => False

def Identified.Trust (verified : Bool) : Identified → Prop
  | .target | .modified | .parts => True
  | .claimed _ => verified
  | .absent | .unidentified => False

/-- The order of the branches is normative. A GET result specified by
status takes priority over even a conflicting Content-Location. -/
def ResponseIdentity (method : String) (status : Nat) (target : Uri.Components)
    (location : Option Uri.Components) (result : Identified) : Prop :=
  if NoContent method status then result = .absent
  else if method = "GET" ∧ status = 200 then result = .target
  else if method = "GET" ∧ status = 203 then result = .modified
  else if method = "GET" ∧ status = 206 then result = .parts
  else if location = some target then result = .target
  else RequestIdentity location result

/-- Retain the actual initiating request, including the method and target.
Versions can use explicit stream IDs or the order of outstanding requests. -/
structure Pending where
  id : Nat
  method : String
  target : RequestTarget
  complete : Bool
  deriving Repr, DecidableEq

inductive Correlation where
  | ordered
  | stream (id : Nat)
  deriving Repr, DecidableEq

def Correlates (mode : Correlation) (pending : List Pending) (p : Pending) : Prop :=
  match mode with
  | .ordered => ∃ rest, pending = p :: rest
  | .stream n => ∃ before after, pending = before ++ p :: after ∧ p.id = n ∧
      ∀ x ∈ before, x.id ≠ n

/-- A response can arrive during the request. An explicit contrary
signal releases the client from the recommendation to keep sending. -/
def ContinueRequest (p : Pending) (stop sending : Bool) : Prop :=
  p.complete = false → stop = false → sending

/-- Waiting is optional. A local timeout is evidence for abandonment,
with no protocol-imposed universal minimum or maximum. -/
def MayAbandon (elapsed allowance : Nat) (responseSeen : Bool) : Prop :=
  responseSeen = false ∧ allowance ≤ elapsed

def InterpretsResponse (mode : Correlation) (pending : List Pending) (m : Message)
    (p : Pending) (kind : PayloadKind) : Prop :=
  Correlates mode pending p ∧ ∃ status reason, m.control = .response status reason ∧
    Payload p.method status kind ∧ ResponseContent p.method status m.content

end Http
