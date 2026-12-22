import Http.Tunnel
import HttpLean.Actions

/-! RFC 9110 §9.3.6. Check destinations, tunnel routes and the sequence
of actions on closure. The caller performs the actual I/O. -/
namespace Http.Tunnel

def destination (usable : Nat → Bool) (s : String) := do
  let pair ← tunnelDestination s
  checked (usable pair.2) pair

theorem destination_iff : destination usable s = some (a,n) ↔ Destination usable s a n := by
  simp [destination, Destination, Option.bind_eq_some_iff, checked_iff, tunnelDestination_iff]

def tcpPort (n : Nat) := 0 < n && n < 65536

theorem tcpPort_iff : tcpPort n ↔ TcpPort n := by simp [tcpPort, TcpPort]; omega

def handles (usable : Nat → Bool) (s : String) (proxy configured originAccepts : Bool) :
    Route → Bool
  | .reject n => 400 ≤ n && n < 600
  | .direct => (proxy || originAccepts) && (destination usable s).isSome
  | .nextProxy => proxy && configured && (destination usable s).isSome

theorem handles_iff : handles u s p c o r ↔ Handles u s p c o r := by
  cases r <;> simp [handles, Handles, Option.isSome_iff_exists, destination_iff, and_assoc]

def restricted (ports : List Nat) (destinations : List String) (s : String) :=
  destinations.contains s || (tunnelDestination s).any (fun pair => ports.contains pair.2)

theorem restricted_iff : restricted ps ds s ↔ Restricted ps ds s := by
  simp [restricted, Restricted, Option.any_eq_true, tunnelDestination_iff]

def response (status : Nat) (headers : Fields) :=
  !successful status ||
    ((values "content-length" headers).isEmpty && (values "transfer-encoding" headers).isEmpty)

theorem response_iff : response s hs ↔ Response s hs := by
  simp [response, Response, ← successful_iff, ← values_iff]
  grind

def receive (status : Nat) (headers : Fields) : Bool × Fields :=
  if successful status then (true,[]) else (false,headers)

theorem receive_iff : receive s hs = (go,fs) ↔ Received s hs go fs := by
  unfold receive
  split <;> simp [Received, ← successful_iff] <;> grind

def shutdown (side : Leg) (pending other : Octets) (sent : Nat) :=
  checked (sent ≤ pending.length)
    [Event.attempt side.other pending,.closeBoth,.discard (pending.drop sent) other]

theorem shutdown_iff : shutdown side pending other sent = some es ↔ Shutdown side pending other sent es := by
  simp only [shutdown, checked_iff, decide_eq_true_eq, Shutdown]
  constructor
  · rintro ⟨le,rfl⟩
    exact ⟨pending.take sent,pending.drop sent,(List.take_append_drop ..).symm,
      by simp [Nat.min_eq_left le],rfl⟩
  · rintro ⟨xs,ys,rfl,rfl,rfl⟩
    simp

end Http.Tunnel
