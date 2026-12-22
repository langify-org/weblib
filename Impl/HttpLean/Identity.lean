import Http.Identity
import HttpLean.Recovery
import HttpLean.Target

/-! RFC 9110 §§4.3.4–5. Verification policy consumes evidence supplied
by a verifier. Only IP literal decoding and matching operate on bytes. -/
namespace Http

def hexadecimal (s : String) : Option Nat := do
  let ns ← s.toList.mapM Uri.Percent.digit
  checked (!s.isEmpty) (ns.foldl (fun n d => n * 16 + d) 0)

theorem hexadecimal_iff : hexadecimal s = some n ↔ Hexadecimal s n := by
  simp [hexadecimal, Option.bind_eq_some_iff, mapM_iff Uri.Percent.digit_iff, checked_iff,
    Hexadecimal]
  grind

namespace Ip

def octet (s : String) : Option UInt8 := do
  let n ← Abnf.Decimal.parse s
  checked (n < 256) n.toUInt8

theorem octet_iff : octet s = some b ↔ Octet s b := by
  simp [octet, Octet, Option.bind_eq_some_iff, Abnf.Decimal.parse_iff, checked_iff]

def v4 (s : String) : Option (List UInt8) := do
  let bs ← (s.splitOn ".").mapM octet
  checked (bs.length == 4) bs

theorem v4_iff : v4 s = some bs ↔ V4 s bs := by
  simp [v4, V4, Option.bind_eq_some_iff, mapM_iff octet_iff, checked_iff]

def group (s : String) : Option (List UInt8) :=
  if s.contains '.' then v4 s else do
    let n ← hexadecimal s
    checked (n < 65536) [(n / 256).toUInt8,(n % 256).toUInt8]

theorem group_iff : group s = some bs ↔ Group s bs := by
  unfold group Group
  split <;> simp [v4_iff, Option.bind_eq_some_iff, hexadecimal_iff, checked_iff, eq_comm (a := bs)]

def groups (s : String) : Option (List UInt8) :=
  ((if s.isEmpty then [] else s.splitOn ":").mapM group).map List.flatten

theorem groups_iff : groups s = some bs ↔ Groups s bs := by
  simp [groups, Groups, Option.map_eq_some_iff, mapM_iff group_iff]

def v6 (s : String) : Option (List UInt8) :=
  match s.splitOn "::" with
  | [t] => do
    let bs ← groups t
    checked (bs.length == 16) bs
  | [left,right] => do
    let a ← groups left
    let b ← groups right
    let n := a.length + b.length
    checked (n < 16) (a ++ List.replicate (16 - n) 0 ++ b)
  | _ => none

theorem v6_iff : v6 s = some bs ↔ V6 s bs := by
  unfold v6 V6
  split
  · rename_i h
    simp [h, Option.bind_eq_some_iff, groups_iff, checked_iff]
  · simp [Option.bind_eq_some_iff, groups_iff, checked_iff, eq_comm (a := bs)]
    grind
  · simp

end Ip

def identity (host : String) : Option Identity := do
  match ← Uri.classify host with
  | .name => checked (!host.isEmpty) (.dns host.toLower)
  | .ipv4 => return .ip (← Ip.v4 host)
  | .ipv6 => return .ip (← Ip.v6 (Uri.literalBody host))
  | .future => none

theorem identity_iff : identity host = some ref ↔ Identity.Of host ref := by
  cases ref <;> unfold identity Identity.Of <;>
    rw [← Uri.classify_iff] <;>
    cases h : Uri.classify host <;> simp [← Uri.classify_iff, h]
  all_goals rename_i k; cases k <;>
    simp [checked_iff, Option.bind_eq_some_iff, Ip.v4_iff, Ip.v6_iff] <;> grind

def Certificate.matches (c : Certificate) : Identity → Bool
  | .dns name => c.dnsMatches name
  | .ip bs => c.addresses.contains bs

theorem Certificate.matches_iff : Certificate.matches c ref ↔ Certificate.Matches c ref := by
  cases ref <;> simp [Certificate.matches, Matches]

def verified (t : Trust) (c : Certificate) (s : String) : Bool :=
  match t with
  | .normal anchors =>
    anchors.any c.validatedBy.contains && (identity s).any c.matches
  | .alternative accept => accept c

theorem verified_iff : verified t c s ↔ Verified t c s := by
  cases t <;> simp [verified, Verified, Option.any_eq_true, identity_iff, Certificate.matches_iff]

def verificationPolicy (mode : ClientMode) (ok logged : Bool) (action : VerificationAction) :=
  match mode with
  | .interactive confirmed => ok || confirmed || action == VerificationAction.badCertificate
  | .automated available enabled => enabled && (ok || !available || logged)

theorem verificationPolicy_iff :
    verificationPolicy m ok logged action ↔ VerificationPolicy m ok logged action := by
  cases m <;> cases action <;> cases ok <;> simp [verificationPolicy, VerificationPolicy] <;> grind

def terminationAdvice (mode : ClientMode) (ok : Bool) (action : VerificationAction) :=
  ok || action == VerificationAction.badCertificate || match mode with
    | .interactive confirmed => confirmed
    | .automated _ _ => false

theorem terminationAdvice_iff : terminationAdvice m ok a ↔ TerminationAdvice m ok a := by
  cases m <;> cases a <;> cases ok <;> simp [terminationAdvice, TerminationAdvice]

end Http
