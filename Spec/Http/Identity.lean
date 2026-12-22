import Http.Target
import Http.Recovery

/-!
# HTTPS reference identities (RFC 9110, June 2022, §§4.3.4–5)

URI syntax and host classification come from RFC 3986. Decode literal
addresses to network-order octets. Certificate chain validation and DNS
name matching per RFC 6125 §6 are inputs from a verifier. A common name
cannot be supplied as a reference identity.
-/
namespace Http

def Hexadecimal (s : String) (n : Nat) : Prop :=
  s ≠ "" ∧ ∃ digits, Each Uri.Percent.Hex s.toList digits ∧
    digits.foldl (fun v d => v * 16 + d) 0 = n

namespace Ip

def Octet (s : String) (b : UInt8) : Prop :=
  ∃ n, Abnf.Decimal.Represents s n ∧ n < 256 ∧ n.toUInt8 = b

/-- Numeric interpretation under the IPv4address grammar. -/
def V4 (s : String) (bytes : List UInt8) : Prop :=
  Each Octet (s.splitOn ".") bytes ∧ bytes.length = 4

/-- A final IPv4 dotted quad occupies two 16-bit words. Validity
and position are checked separately by the URI grammar. -/
def Group (s : String) (bs : List UInt8) : Prop :=
  if s.contains '.' then V4 s bs else
    ∃ n, Hexadecimal s n ∧ n < 65536 ∧ bs = [(n / 256).toUInt8,(n % 256).toUInt8]

def Groups (s : String) (bs : List UInt8) : Prop :=
  ∃ parts, Each Group (if s.isEmpty then [] else s.splitOn ":") parts ∧ parts.flatten = bs

/-- Expand the single compressed run to the number of zero octets
needed to fill the address. No truncation of excessive groups. -/
def V6 (s : String) (bytes : List UInt8) : Prop :=
  match s.splitOn "::" with
  | [t] => Groups t bytes ∧ bytes.length = 16
  | [left, right] =>
    ∃ a b, Groups left a ∧ Groups right b ∧ a.length + b.length < 16 ∧
      bytes = a ++ List.replicate (16 - (a.length + b.length)) 0 ++ b
  | _ => False

theorem V6.width (h : V6 s bytes) : bytes.length = 16 := by
  unfold V6 at h
  split at h
  · exact h.2
  · obtain ⟨_,_,_,_,_,rfl⟩ := h
    simp
    omega
  · contradiction

end Ip

inductive Identity where
  | dns (name : String)
  | ip (bytes : List UInt8)
  deriving Repr, DecidableEq

/-- §4.3.5 defines IP-ID only for IPv4 and IPv6. Neither the brackets
nor the textual choice of compression participate in the comparison. -/
def Identity.Of (host : String) : Identity → Prop
  | .dns name => Uri.Classifies host .name ∧ host ≠ "" ∧ name = host.toLower
  | .ip bs => (Uri.Classifies host .ipv4 ∧ Ip.V4 host bs) ∨
    (Uri.Classifies host .ipv6 ∧ Ip.V6 (Uri.literalBody host) bs)

theorem Identity.ip_width (h : Of s (.ip bytes)) : bytes.length = 4 ∨ bytes.length = 16 := by
  rcases h with ⟨_,v4⟩ | ⟨_,v6⟩
  · exact .inl v4.2
  · exact .inr v6.width

structure Certificate where
  validatedBy : List String
  dnsMatches : String → Bool
  addresses : List (List UInt8)

def Certificate.Matches (c : Certificate) : Identity → Prop
  | .dns name => c.dnsMatches name
  | .ip bs => bs ∈ c.addresses

/-- Default verification requires both a chain to a configured anchor
and an acceptable service identity. Special configurations supply an
independent verification result, e.g. for a pinned certificate. -/
inductive Trust where
  | normal (anchors : List String)
  | alternative (accept : Certificate → Bool)

def Verified (t : Trust) (c : Certificate) (host : String) : Prop :=
  match t with
  | .normal anchors =>
    (∃ anchor ∈ anchors, anchor ∈ c.validatedBy) ∧
      ∃ ref, Identity.Of host ref ∧ c.Matches ref
  | .alternative accept => accept c

inductive ClientMode where
  | interactive (confirmed : Bool)
  | automated (logAvailable checkCanBeEnabled : Bool)
  deriving Repr, DecidableEq

inductive VerificationAction where
  | proceed
  | badCertificate
  deriving Repr, DecidableEq

/-- §4.3.4. On failed verification, an interactive user must confirm
before proceeding. For automated clients the audit log and availability
of an enabled setting are mandatory. Termination is recommended. -/
def VerificationPolicy (mode : ClientMode) (ok logged : Bool) (action : VerificationAction) : Prop :=
  match mode with
  | .interactive confirmed => ok = false → action = .proceed → confirmed
  | .automated available enabled => enabled ∧ (ok = false → available → logged)

def TerminationAdvice (mode : ClientMode) (ok : Bool) (action : VerificationAction) : Prop :=
  match mode with
  | .automated _ _ => ok = false → action = .badCertificate
  | .interactive confirmed => ok = false → confirmed = false → action = .badCertificate

end Http
