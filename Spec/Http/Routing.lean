import Http.Connection
import Http.Method

/-! RFC 9110 §§7, 7.3, 7.6–7.7. The usual cache/proxy/origin order
is a routing profile. It is not an additional HTTP validity condition. -/
namespace Http.Routing

inductive Route where
  | cache
  | proxy (uri : Uri.Components)
  | handler (scheme : String)
  deriving Repr, DecidableEq

structure Client where
  cache : Uri.Components → Bool
  proxy : Uri.Components → Option Uri.Components

def Client.Routes (c : Client) (target : Uri.Components) : Route → Prop
  | .cache => c.cache target
  | .proxy u => c.cache target = false ∧ c.proxy target = some u
  | .handler s => c.cache target = false ∧ c.proxy target = none ∧ target.scheme = some s

/-- A connection, new or reused, has a next hop distinct from the
effective target. Proxy service never substitutes a different target. -/
def Dispatch (expectedHop connectedTo requested carried : Uri.Components)
    (established : Bool) : Prop :=
  established ∧ connectedTo = expectedHop ∧ carried = requested

/-- For the ordinary HTTP schemes, bind a dispatched target to the
authority of the origin in the parsed address. -/
def OriginDispatch (p : Peer) (a : Address) (carried : Uri.Components) : Prop :=
  carried = a.components ∧ ∃ o, Origin.Of a o ∧ p.Authority o

def ReturnPath (inbound outbound : List Nat) : Prop := outbound = inbound.reverse

def LoopSafe (own : List Origin) (next : Origin) (protectedLoop : Bool) : Prop :=
  next ∈ own → protectedLoop

def HandleLocal (own : List Origin) (next : Origin) (direct : Bool) : Prop :=
  next ∈ own → direct

/-- Unrecognized method, status or field is not on its own a reason
to block an otherwise forwardable message. -/
def Extensions (permitted recognized forwarded : Bool) : Prop :=
  permitted → recognized = false → forwarded

/-- A receiver must be prepared for the complete data in one delivery.
The chunks are abstract transport units, not HTTP transfer codings. -/
def Buffering (chunks : List Octets) (one : List Octets) : Prop :=
  one = [chunks.flatten]

theorem Buffering.preserves (h : Buffering chunks one) : one.flatten = chunks.flatten := by
  rw [h]
  simp

def HostChange (fullyQualified : Bool) (domain before after : String) : Prop :=
  after = before ∨ (fullyQualified = false ∧ after = before ++ "." ++ domain)

theorem HostChange.qualified (h : HostChange true d a b) : b = a :=
  h.resolve_right (fun s => by cases s.1)

/-- Only a rewriting required by the forwarding protocol can replace
the original path or query. The protocol supplies those components. -/
def PathChange (before after : Uri.Components) (required : Option (String × Option String)) : Prop :=
  match required with
  | none => after.path = before.path ∧ after.query = before.query
  | some (p,q) => after.path = p ∧ after.query = q

/-- Only the response content is compared, after removing any transfer
coding. Changes of framing are not content transformations. -/
def ContentChange (noTransform : Bool) (before after : Option Octets) : Prop :=
  noTransform → after = before

def TransformationStatus (changed : Bool) (before after : Nat) : Prop :=
  after = before ∨ (changed ∧ before = 200 ∧ after = 203)

def HeaderAdvice (protectedField definition privacy security : Bool) (before after : List String) : Prop :=
  protectedField → before ≠ after → definition ∨ privacy ∨ security

end Http.Routing
