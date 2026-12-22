import Http.Actions

/-! RFC 9110 §9.3.6. Tunnel routing is a capability decision. A
successful CONNECT switches immediately after the header section.
Transport evidence supplies delivery counts during orderly shutdown. -/
namespace Http.Tunnel

/-- The destination must include a numeric port, even if the source
identifier used a scheme default. The transport decides which port
numbers can be used. -/
def Destination (usable : Nat → Bool) (s : String) (a : Uri.Authority) (n : Nat) : Prop :=
  TunnelDestination s a n ∧ usable n

def TcpPort (n : Nat) := 1 ≤ n ∧ n ≤ 65535

inductive Route where
  | direct
  | nextProxy
  | reject (status : Nat)
  deriving Repr, DecidableEq

def Handles (usable : Nat → Bool) (s : String) (proxy configured originAccepts : Bool) :
    Route → Prop
  | .reject n => 400 ≤ n ∧ n < 600
  | .direct => (proxy ∨ originAccepts) ∧ ∃ a n, Destination usable s a n
  | .nextProxy => proxy ∧ configured ∧ ∃ a n, Destination usable s a n

theorem Handles.invalid (h : Handles usable s p c o r)
    (bad : ¬∃ a n, Destination usable s a n) : ∃ n, r = .reject n := by
  cases r with
  | reject n => exact ⟨n,rfl⟩
  | direct => exact False.elim (bad h.2)
  | nextProxy => exact False.elim (bad h.2.2)

/-- A CONNECT proxy should limit destinations. Ports and exact targets
are independent ways of expressing an allowlist. -/
def Restricted (ports : List Nat) (destinations : List String) (s : String) : Prop :=
  s ∈ destinations ∨ ∃ a n, TunnelDestination s a n ∧ n ∈ ports

def Response (status : Nat) (headers : Fields) : Prop :=
  Successful status →
    Selects "content-length" headers [] ∧ Selects "transfer-encoding" headers []

/-- Project only fields subject to ordinary framing interpretation.
After a success, none of those fields has effect, even if present. -/
def Received (status : Nat) (headers : Fields) (switch : Bool) (effective : Fields) : Prop :=
  (Successful status ∧ switch ∧ effective = []) ∨
  (¬Successful status ∧ switch = false ∧ effective = headers)

theorem Received.ignore (h : Received status hs go fields) (ok : Successful status) :
    go ∧ fields = [] := (h.resolve_right fun a => a.1 ok).2

/-- The two queues are directed. Closing either leg must first trigger
an attempt to send all pending data from that leg. After closing both
connections, discard the undelivered suffix and the other queue. -/
inductive Leg where
  | client | server
  deriving DecidableEq, Repr

def Leg.other : Leg → Leg
  | .client => .server
  | .server => .client

inductive Event where
  | attempt (toSide : Leg) (bytes : Octets)
  | closeBoth
  | discard (fromClosed fromOther : Octets)
  deriving Repr, DecidableEq

def Shutdown (side : Leg) (pending other : Octets) (sent : Nat) (events : List Event) : Prop :=
  ∃ delivered rest, pending = delivered ++ rest ∧ delivered.length = sent ∧
    events = [.attempt side.other pending,.closeBoth,.discard rest other]

theorem Shutdown.closes (h : Shutdown side pending other sent es) : es[1]? = some .closeBoth := by
  obtain ⟨_,_,_,_,rfl⟩ := h
  rfl

end Http.Tunnel
