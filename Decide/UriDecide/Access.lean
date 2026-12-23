import Uri.Access
import UriDecide.Names

namespace Uri

def display (s : String) : Option Display :=
  (parseAuthority s).map fun a => ⟨a.host,a.port⟩

theorem display_iff : display s = some d ↔ Shows s d := by
  cases d
  simp [display, Shows, Option.map_eq_some_iff, parseAuthority_iff]
  grind

def password (a : Authority) : Bool :=
  a.user.any fun u => (cut ':' u).2.any (!·.isEmpty)

theorem password_iff : password a ↔ Password a := by
  simp [password, Password, Option.any_eq_true]

def permits (a : Authority) : Use → Bool
  | .publish sensitive => !sensitive && !password a
  | .store encrypted => encrypted || !password a

theorem permits_iff : permits a purpose ↔ Permits a purpose := by
  cases purpose <;> simp [permits, Permits, ← Bool.not_eq_true, password_iff] <;> grind

def tcpPort (p : TcpPolicy) (scheme : String) (port : Option String) : Option Nat :=
  match port with
  | none | some "" => p.defaultPort scheme
  | some s => Abnf.Decimal.parse s

theorem tcpPort_iff : tcpPort p scheme port = some n ↔ UsesPort p scheme port n := by
  cases port with
  | none => simp [tcpPort, UsesPort]
  | some s =>
    by_cases h : s = "" <;> simp [tcpPort, UsesPort, h, Abnf.Decimal.parse_iff]

def contact (p : TcpPolicy) (scheme : String) (a : Authority) : Bool :=
  let ips := p.lookup a.host
  (tcpPort p scheme.toLower a.port).any (fun n =>
    n ≤ 65535 && (1024 ≤ n || p.compatible scheme.toLower n)) &&
    !ips.isEmpty && ips.all p.allowed

theorem contact_iff : contact p scheme a ↔ Contact p scheme a := by
  simp [contact, Contact, Option.any_eq_true, tcpPort_iff, and_assoc]
  grind

def checkField (p : Backend) (item : EncodedField) : Option Payload := do
  let bytes ← Percent.bytes item.2.toList
  guard ((p.binary item.1 || !bytes.contains 0) && p.allowed item.1 bytes)
  return (item.1,bytes)

theorem checkFields_iff :
    xs.mapM (checkField p) = some ys ↔ Checked p xs ys := by
  induction xs generalizing ys with
  | nil =>
    constructor
    · intro eq; cases eq; exact .empty
    · intro h; cases h; rfl
  | cons x xs ih =>
    obtain ⟨f,raw⟩ := x
    simp only [List.mapM_cons, checkField, bind, Option.bind_eq_some_iff, ih, Percent.bytes_iff]
    simp [guard, and_assoc]
    constructor
    · rintro ⟨_,_,⟨_,dec,nul,ok,rfl,rfl⟩,_,h,rfl⟩
      exact .cons dec (by grind) ok h
    · intro h
      cases h with
      | cons dec nul ok rest => exact ⟨_,_,⟨_,dec,by grind,ok,rfl,rfl⟩,_,rest,rfl⟩

def inspectData (p : Backend) (s : String) : Option (List Payload) := do
  (p.fields (← parse s)).mapM (checkField p)

theorem inspectData_iff : inspectData p s = some out ↔ AcceptsData p s out := by
  simp only [inspectData, AcceptsData, bind, Option.bind_eq_some_iff, parse_iff, checkFields_iff]

def transport (s : String) : Option Components :=
  if isUri s then some (split s).withoutFragment else none

theorem transport_iff : transport s = some out ↔ Transport s out := by
  simp [transport,Transport,isUri_iff,eq_comm (a := out)]

end Uri
