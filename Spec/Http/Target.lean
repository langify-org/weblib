import Http.Fields
import Uri

/-!
# Identifiers and request targets (RFC 9110, June 2022, §§4.1–4.3.1, 7.1–7.2)

Keep the RFC 3986 partition, including empty delimiters. HTTP origin
identity, URI comparison for a purpose and suitability for transmission
are different relations. A reference can have a fragment even though a
request target cannot.
-/
namespace Http

/-- Unlike path-absolute this allows a leading double slash. -/
def AbsolutePath (s : String) : Prop := s ≠ "" ∧ Uri.Part "path-abempty" s

def PartialUri (s : String) (c : Uri.Components) : Prop :=
  Uri.Partition s c ∧ c.scheme = none ∧ c.fragment = none

def UriCapacity (send receive : Nat) : Prop := 8000 ≤ send ∧ 8000 ≤ receive

inductive Scheme where
  | http | https
  deriving Repr, DecidableEq

def Scheme.name : Scheme → String
  | .http => "http"
  | .https => "https"

def Scheme.defaultPort : Scheme → Nat
  | .http => 80
  | .https => 443

def Scheme.Spells (s : Option String) (k : Scheme) : Prop :=
  s.map String.toLower = some k.name

/-- Empty and absent are different syntax with the same HTTP default.
A nonempty numeric port can be outside an endpoint's usable range. -/
def Port (k : Scheme) (raw : Option String) (n : Nat) : Prop :=
  ((raw = none ∨ raw = some "") ∧ n = k.defaultPort) ∨
  ∃ s, raw = some s ∧ Abnf.Decimal.Represents s n

structure Address where
  components : Uri.Components
  scheme : Scheme
  authority : Uri.Authority
  deriving Repr, DecidableEq

/-- A reference with an HTTP(S) scheme. Includes the generic userinfo
and empty host alternatives, subject to separate prohibitions below. -/
def Address.Reference (s : String) (a : Address) : Prop :=
  Uri.Partition s a.components ∧ Scheme.Spells a.components.scheme a.scheme ∧
  ∃ raw, a.components.authority = some raw ∧ Uri.Authority.Describes raw a.authority

def Address.Syntax (s : String) (a : Address) : Prop :=
  Address.Reference s a ∧ a.components.fragment = none

/-- Both participants reject an empty host. Senders also omit userinfo,
including the delimiter alone, from targets and field references. -/
def Address.Valid (a : Address) : Prop := a.authority.host ≠ ""

def Address.Producer (a : Address) : Prop := a.Valid ∧ a.authority.user = none

/-- §4.2.4. Recipient advice for an untrusted source. -/
def Address.Preferred (trusted : Bool) (a : Address) : Prop :=
  a.Valid ∧ (trusted = false → a.authority.user = none)

theorem Address.Producer.receivable (h : Producer a) (trusted : Bool) : Preferred trusted a :=
  ⟨h.1, fun _ => h.2⟩

structure Origin where
  scheme : Scheme
  host : String
  port : Nat
  deriving Repr, DecidableEq

/-- §4.3.1. The origin key always contains a numeric port. -/
def Origin.Of (a : Address) (origin : Origin) : Prop :=
  a.Valid ∧ origin.scheme = a.scheme ∧ origin.host = a.authority.host.toLower ∧
  Port a.scheme a.authority.port origin.port

theorem Origin.scheme_separates (x : Of a p) (y : Of b q) (h : a.scheme ≠ b.scheme) : p ≠ q :=
  fun e => h (x.2.1.symm.trans ((congrArg Origin.scheme e).trans y.2.1))

/-- Empty path normalization is sensitive to the OPTIONS target. -/
def profiles (method : String) : Uri.Profiles := fun s =>
  let profile := fun (k : Scheme) =>
    some ({ defaultPort := some k.defaultPort, slash := method != "OPTIONS" } : Uri.Profile)
  if s = "http" then profile .http else if s = "https" then profile .https else none

def Normalizes (method raw : String) (key : Uri.Components) : Prop :=
  ∃ a, Address.Reference raw a ∧ a.Valid ∧ Uri.NormalForm (profiles method) a.components key

inductive Comparison where
  | exact | syntax | scheme
  deriving Repr, DecidableEq

def Comparison.rules (method : String) : Comparison → Uri.Method
  | .exact => .exact
  | .syntax => .syntaxOnly
  | .scheme => .scheme (profiles method)

/-- §4.2.3 permits several strengths of comparison. Negative results
do not establish that resources are distinct. -/
def Compares (level : Comparison) (method : String) (a b : Address) (same : Bool) : Prop :=
  a.Valid ∧ b.Valid ∧
    Uri.Compares .identifier (level.rules method) a.components b.components same

def ConsistentNames (a b : Address) (method : String) (distinct : Bool) : Prop :=
  distinct → ∀ level, ¬ Compares level method a b true

/-- §7.1. A generic target need not use one of the two HTTP schemes. -/
def TargetUri (base ref : String) (out : Uri.Components) : Prop :=
  ∃ resolved, Uri.Resolves base ref resolved ∧ out = resolved.withoutFragment

theorem TargetUri.no_fragment (h : TargetUri base ref c) : c.fragment = none := by
  obtain ⟨_,_,rfl⟩ := h
  rfl

theorem TargetUri.unique (a : TargetUri base ref x) (b : TargetUri base ref y) : x = y := by
  obtain ⟨_,p,rfl⟩ := a
  obtain ⟨_,q,rfl⟩ := b
  rw [p.unique q]

/-- §7.2. Host allows an empty port, but never userinfo. The empty
host restriction for the HTTP(S) schemes is applied separately. -/
def Host (raw : String) (a : Uri.Authority) : Prop :=
  Uri.Authority.Describes raw a ∧ a.user = none

/-- Only CONNECT uses a tunnel destination. Only OPTIONS can use the
server-wide form. Represent the ordinary case by the reconstructed URI. -/
inductive RequestTarget where
  | ordinary (uri : Uri.Components)
  | tunnel (destination : String)
  | server
  deriving Repr, DecidableEq

def TunnelDestination (s : String) (a : Uri.Authority) (port : Nat) : Prop :=
  Host s a ∧ a.host ≠ "" ∧ ∃ text, a.port = some text ∧ Abnf.Decimal.Represents text port

def RequestTarget.Allowed (method : String) : RequestTarget → Prop
  | .ordinary u => method ≠ "CONNECT" ∧ u.scheme.isSome ∧ u.fragment = none
  | .tunnel s => method = "CONNECT" ∧ ∃ a port, TunnelDestination s a port
  | .server => method = "OPTIONS"

/-- §7.2. The transport supplies any effective pseudo-field value.
If both sources appear, this sender gives the same information in both. -/
def HostSource (authority : String) (pseudo : Option String) (headers : Fields) : Prop :=
  (∃ a, Host authority a) ∧
  ((Selects "host" headers [authority] ∧ (pseudo = none ∨ pseudo = some authority)) ∨
    (Selects "host" headers [] ∧ pseudo = some authority))

def HostFirst (headers : Fields) : Prop :=
  Selects "host" headers [] ∨ ∃ f fs, headers = f :: fs ∧ SameName f.name "host"

end Http
