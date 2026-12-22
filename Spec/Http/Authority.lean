import Http.Identity

/-!
# Authoritative access (RFC 9110, June 2022, §§4.2.2, 4.3, 7.2, 7.4)

Model the direct mechanisms and evidence of a separate delegation.
The resolver, certificate verifier and channel supply facts about one
connection. These judgments never perform network operations.
-/
namespace Http

structure Channel where
  established : Bool
  authenticated : Origin → Bool
  confidentiality : Bool
  integrity : Bool

def Channel.Secured (c : Channel) (o : Origin) : Prop :=
  c.established ∧ c.authenticated o ∧ c.confidentiality ∧ c.integrity

/-- Required both before sending and before accepting the response. -/
def Channel.Admissible (c : Channel) (o : Origin) : Prop :=
  o.scheme = .https → c.Secured o

/-- Extensions sharing state among origins should guard against leaking
information obtained on a secured channel. -/
def ProtectedShare (sourceSecured sensitive : Bool) (target : Channel) (o : Origin) : Prop :=
  sourceSecured → sensitive → target.Secured o

structure Peer where
  channel : Channel
  major : Nat
  openedFor : Origin
  tcp : Bool
  address : List UInt8
  port : Nat
  resolved : String → List (List UInt8)
  couldConnect : Origin → Bool
  announced : List Origin

/-- Direct TCP access uses the exact literal bytes or a resolved address.
The same check protects an interception proxy using a Host value. -/
def Peer.Addressed (p : Peer) (host : String) : Prop :=
  Identity.Of host (.ip p.address) ∨
    ∃ name, Identity.Of host (.dns name) ∧ p.address ∈ p.resolved name

def Peer.Direct (p : Peer) (o : Origin) : Prop :=
  p.channel.established ∧ p.tcp ∧ p.port = o.port ∧ p.Addressed o.host

/-- Authority for HTTPS uses the secured connection, not the remote
TCP port. For HTTP/2 and HTTP/3 a matching certificate is not enough
for coalescing without reachability or an equivalent ORIGIN assertion. -/
def Peer.Authority (p : Peer) (o : Origin) : Prop :=
  match o.scheme with
  | .http => p.Direct o
  | .https => p.channel.Secured o ∧
    (if p.major ≤ 1 then p.openedFor = o else p.couldConnect o ∨ o ∈ p.announced)

def Peer.Answer (p : Peer) (o : Origin) (delegated : Bool)
    (target requested : Uri.Components) (status : Nat) : Prop :=
  target = requested ∧ 200 ≤ status ∧ status < 600 ∧
    p.channel.Admissible o ∧ (p.Authority o ∨ delegated)

/-- Responsibility for shared credentials extends to every service with
access to them. A service can instead reject a wrong origin. -/
def Responsible (controlled rejected : List Origin) (shared : List Origin) : Prop :=
  ∀ o ∈ shared, o ∈ controlled ∨ o ∈ rejected

/-- §7.4. A trusted gateway is an explicit exception. Passing this gate
does not force the origin to serve the request. -/
def Appropriate (c : Channel) (target : Origin) (gateway otherRequirements : Bool) : Prop :=
  gateway ∨ (otherRequirements ∧ c.Admissible target)

theorem Appropriate.https (h : Appropriate c o false other) (tls : o.scheme = .https) :
    c.Secured o := (h.resolve_left (by decide)).2 tls

end Http
