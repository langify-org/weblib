import Http.Authority
import HttpLean.Identity

/-! RFC 9110 §§4.2.2, 4.3 and 7.4. These predicates gate use of
an already established session under supplied verifier evidence. -/
namespace Http

def Channel.secured (c : Channel) (o : Origin) :=
  c.established && c.authenticated o && c.confidentiality && c.integrity

theorem Channel.secured_iff : Channel.secured c o ↔ Channel.Secured c o := by
  simp [secured, Secured, and_assoc]

def Channel.admissible (c : Channel) (o : Origin) := o.scheme != .https || c.secured o

theorem Channel.admissible_iff : Channel.admissible c o ↔ Channel.Admissible c o := by
  simp [admissible, Admissible, secured_iff]
  grind

def protectedShare (sourceSecured sensitive : Bool) (c : Channel) (o : Origin) :=
  !(sourceSecured && sensitive) || c.secured o

theorem protectedShare_iff : protectedShare s t c o ↔ ProtectedShare s t c o := by
  cases s <;> cases t <;> simp [protectedShare, ProtectedShare, Channel.secured_iff]

def Peer.addressed (p : Peer) (host : String) : Bool :=
  match identity host with
  | some (.ip bs) => p.address == bs
  | some (.dns n) => (p.resolved n).contains p.address
  | none => false

theorem Peer.addressed_iff : Peer.addressed p s ↔ Peer.Addressed p s := by
  simp only [addressed, Addressed, ← identity_iff]
  split <;> simp_all [eq_comm (a := p.address)]

def Peer.direct (p : Peer) (o : Origin) :=
  p.channel.established && p.tcp && p.port == o.port && p.addressed o.host

theorem Peer.direct_iff : Peer.direct p o ↔ Peer.Direct p o := by
  simp [direct, Direct, addressed_iff, and_assoc]

def Peer.authority (p : Peer) (o : Origin) : Bool :=
  match o.scheme with
  | .http => p.direct o
  | .https => p.channel.secured o &&
    if p.major ≤ 1 then p.openedFor == o else p.couldConnect o || p.announced.contains o

theorem Peer.authority_iff : Peer.authority p o ↔ Peer.Authority p o := by
  unfold authority Authority
  cases o.scheme
  · exact direct_iff
  · simp [Channel.secured_iff]

def Peer.answer (p : Peer) (o : Origin) (delegated : Bool)
    (target requested : Uri.Components) (status : Nat) :=
  target == requested && 200 ≤ status && status < 600 &&
    p.channel.admissible o && (p.authority o || delegated)

theorem Peer.answer_iff : Peer.answer p o d t r n ↔ Peer.Answer p o d t r n := by
  simp [answer, Answer, Channel.admissible_iff, authority_iff, and_assoc]

def responsible (controlled rejected shared : List Origin) :=
  shared.all fun o => controlled.contains o || rejected.contains o

theorem responsible_iff : responsible c r s ↔ Responsible c r s := by
  simp [responsible, Responsible]

def appropriate (c : Channel) (o : Origin) (gateway other : Bool) :=
  gateway || (other && c.admissible o)

theorem appropriate_iff : appropriate c o g s ↔ Appropriate c o g s := by
  simp [appropriate, Appropriate, Channel.admissible_iff]

end Http
