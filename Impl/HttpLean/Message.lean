import Http.Message
import HttpLean.Version
import HttpLean.Authority

/-! RFC 9110 §§3, 6–6.4.2, 7.5. Interpret only content separated from
framing and correlated with the retained request. -/
namespace Http

def assemble (x : Transfer) : Message :=
  ⟨x.version,x.control,⟨x.headers,x.trailers⟩,x.chunks.map List.flatten⟩

theorem assemble_iff : assemble x = m ↔ Assembles x m := by
  obtain ⟨v,c,⟨hs,ts⟩,content⟩ := m
  cases h : x.chunks <;> cases content <;> simp [assemble, Assembles, h, and_assoc] <;> grind

def Framing.complete (n : Nat) (closed error : Bool) : Framing → Bool
  | .length size => size ≤ n
  | .explicitEnd seen => seen
  | .implicitClose => closed && !error

theorem Framing.complete_iff : complete n c e f ↔ Complete n c e f := by
  cases f <;> simp [complete, Complete]

def canInferAgent (c : Channel) (o : Origin) (dedicated : Bool) :=
  c.secured o && dedicated

theorem canInferAgent_iff : canInferAgent c o d ↔ CanInferAgent c o d := by
  simp [canInferAgent, CanInferAgent, Channel.secured_iff]

def userChoice (mustReport displayed logged mustConfirm configured confirmed acted : Bool) :=
  (!mustReport || displayed || logged) && (!mustConfirm || !acted || configured || confirmed)

theorem userChoice_iff : userChoice a b c d e f g ↔ UserChoice a b c d e f g := by
  simp [userChoice, UserChoice]
  grind

def Role.applies (role : Role) (inbound http : Bool) : Option Role :=
  match role with
  | .gateway => if inbound then checked http .userAgent else some .origin
  | .tunnel => none
  | r => some r

theorem Role.applies_iff : applies r i h = x ↔ Applies r i h x := by
  cases r <;> simp [applies, Applies, eq_comm (a := x)]
  cases i <;> cases h <;> simp [checked]

def blindRelay (input output : Octets) (closed active : Bool) :=
  input == output && closed != active

theorem blindRelay_iff : blindRelay i o c a ↔ BlindRelay i o c a := by
  cases c <;> cases a <;> simp [blindRelay, BlindRelay, eq_comm (a := o)]

def cacheUse (role : Role) (enabled stored applicable : Bool) :=
  role != .tunnel && enabled && stored && applicable

theorem cacheUse_iff : cacheUse r e s a ↔ CacheUse r e s a := by
  simp [cacheUse, CacheUse, and_assoc]

def successful (s : Nat) := 200 ≤ s && s < 300
def interim (s : Nat) := 100 ≤ s && s < 200

theorem successful_iff : successful s ↔ Successful s := by simp [successful, Successful]
theorem interim_iff : interim s ↔ Interim s := by simp [interim, Interim]

def noContent (m : String) (s : Nat) :=
  m == "HEAD" || interim s || s == 204 || s == 304 || (m == "CONNECT" && successful s)

theorem noContent_iff : noContent m s ↔ NoContent m s := by
  simp [noContent, NoContent, interim_iff, successful_iff, or_assoc]

def payload (m : String) (s : Nat) : PayloadKind :=
  if m == "CONNECT" && successful s then .tunnel
  else if noContent m s then .none else .stream

theorem payload_iff : payload m s = kind ↔ Payload m s kind := by
  have implied : m = "CONNECT" ∧ Successful s → NoContent m s :=
    fun h => .inr (.inr (.inr (.inr h)))
  unfold payload
  split
  · rename_i h
    have yes := implied (by simpa [successful_iff] using h)
    cases kind <;> simp_all [Payload, successful_iff]
  · split <;> cases kind <;> simp_all [Payload, successful_iff, noContent_iff] <;> grind

def responseContent (m : String) (s : Nat) (content : Option Octets) :=
  if noContent m s then content.isNone
  else content.any fun bytes => s != 205 || bytes.isEmpty

theorem responseContent_iff : responseContent m s c ↔ ResponseContent m s c := by
  simp [responseContent, ResponseContent, noContent_iff, Option.any_eq_true]
  split <;> grind

def requestIdentity : Option Uri.Components → Identified
  | none => .unidentified
  | some location => .claimed location

theorem requestIdentity_iff : requestIdentity l = i ↔ RequestIdentity l i := by
  cases l <;> cases i <;> simp [requestIdentity, RequestIdentity]

def Identified.trust (verified : Bool) : Identified → Bool
  | .claimed _ => verified
  | .absent | .unidentified => false
  | _ => true

theorem Identified.trust_iff : trust v i ↔ Trust v i := by cases i <;> simp [trust, Trust]

def responseIdentity (m : String) (s : Nat) (target : Uri.Components)
    (location : Option Uri.Components) : Identified :=
  if noContent m s then .absent
  else if m == "GET" && s == 200 then .target
  else if m == "GET" && s == 203 then .modified
  else if m == "GET" && s == 206 then .parts
  else if location == some target then .target
  else requestIdentity location

theorem responseIdentity_iff : responseIdentity m s t l = i ↔ ResponseIdentity m s t l i := by
  simp [responseIdentity, ResponseIdentity, noContent_iff, ← requestIdentity_iff]
  repeat' split
  all_goals first | exact eq_comm | exact Iff.rfl

def correlate (mode : Correlation) (pending : List Pending) :=
  match mode with
  | .ordered => pending.head?
  | .stream n => pending.find? (·.id == n)

theorem correlate_iff : correlate mode pending = some p ↔ Correlates mode pending p := by
  cases mode with
  | ordered => cases pending <;> simp [correlate, Correlates]
  | stream n =>
    simp [correlate, Correlates, List.find?_eq_some_iff_append]
    grind

def continueRequest (p : Pending) (stop sending : Bool) := p.complete || stop || sending

theorem continueRequest_iff : continueRequest p s b ↔ ContinueRequest p s b := by
  simp [continueRequest, ContinueRequest]
  grind

def mayAbandon (elapsed allowance : Nat) (responseSeen : Bool) :=
  !responseSeen && allowance ≤ elapsed

theorem mayAbandon_iff : mayAbandon n t r ↔ MayAbandon n t r := by
  simp [mayAbandon, MayAbandon]

def interpretResponse (mode : Correlation) (pending : List Pending) (m : Message) :
    Option (Pending × PayloadKind) := do
  let p ← correlate mode pending
  match m.control with
  | .request .. => none
  | .response status _ =>
    checked (responseContent p.method status m.content) (p, payload p.method status)

theorem interpretResponse_iff :
    interpretResponse mode pending m = some (p,k) ↔ InterpretsResponse mode pending m p k := by
  cases h : m.control <;>
    simp [interpretResponse, InterpretsResponse, Option.bind_eq_some_iff, h, correlate_iff,
      checked_iff, responseContent_iff, payload_iff] <;> grind

end Http
