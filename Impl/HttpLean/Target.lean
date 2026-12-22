import Http.Target
import HttpLean.Fields
import UriLean

/-! RFC 9110 §§4.1–4.3.1 and 7.1–7.2. Use the checked
RFC 3986 parsers, resolver and comparison profiles. -/
namespace Http

def checked (ok : Bool) (x : α) : Option α := if ok then some x else none

theorem checked_iff : checked ok x = some y ↔ ok ∧ x = y := by
  cases ok <;> simp [checked]

def absolutePath (s : String) : Bool :=
  !s.isEmpty &&
    Abnf.check Uri.grammar "path-abempty" 64 (by decide +kernel) (s.toList.map Char.toNat)

theorem absolutePath_iff : absolutePath s ↔ AbsolutePath s := by
  simp only [absolutePath, AbsolutePath, Bool.and_eq_true]
  apply and_congr
  · simp
  · exact Abnf.check_iff

def partialUri (s : String) : Option Uri.Components := do
  let c ← Uri.parse s
  checked (c.scheme.isNone && c.fragment.isNone) c

theorem partialUri_iff : partialUri s = some c ↔ PartialUri s c := by
  simp [partialUri, Option.bind_eq_some_iff, Uri.parse_iff, checked_iff, PartialUri]

def uriCapacity (send receive : Nat) : Bool := decide (8000 ≤ min send receive)

theorem uriCapacity_iff : uriCapacity send receive ↔ UriCapacity send receive := by
  simp [uriCapacity, UriCapacity, Nat.le_min]

def Scheme.read (s : Option String) : Option Scheme :=
  if s.map String.toLower == some "http" then some .http
  else checked (s.map String.toLower == some "https") .https

theorem Scheme.read_iff : Scheme.read s = some k ↔ Scheme.Spells s k := by
  unfold read Spells
  split
  · rename_i h
    rw [beq_iff_eq] at h
    rw [h]
    cases k <;> decide +kernel
  · rename_i h
    cases k
    · simp [checked_iff, name, show s.map String.toLower ≠ some "http" from mt beq_iff_eq.mpr h]
    · simp [checked_iff, name]

def portNumber (k : Scheme) : Option String → Option Nat
  | none => some k.defaultPort
  | some text => if text.isEmpty then some k.defaultPort else Abnf.Decimal.parse text

theorem portNumber_iff : portNumber k raw = some n ↔ Port k raw n := by
  cases raw with
  | none => simp [portNumber, Port, eq_comm]
  | some s =>
    by_cases h : s = ""
    · subst s
      simp [portNumber, Port, Abnf.Decimal.Represents, eq_comm (a := k.defaultPort)]
    · simp [portNumber, Port, h, Abnf.Decimal.parse_iff]

def parseAddress (s : String) : Option Address := do
  let c ← Uri.parse s
  let k ← Scheme.read c.scheme
  let raw ← c.authority
  let a ← Uri.parseAuthority raw
  return ⟨c,k,a⟩

theorem parseAddress_iff : parseAddress s = some a ↔ Address.Reference s a := by
  cases a
  simp [parseAddress, Option.bind_eq_some_iff, Address.Reference, Uri.parse_iff, Scheme.read_iff,
    Uri.parseAuthority_iff]
  grind

def httpUri (s : String) : Option Address := do
  let a ← parseAddress s
  checked a.components.fragment.isNone a

theorem httpUri_iff : httpUri s = some a ↔ Address.Syntax s a := by
  simp [httpUri, Option.bind_eq_some_iff, parseAddress_iff, Address.Syntax, checked_iff]

def Address.valid (a : Address) := !a.authority.host.isEmpty

theorem Address.valid_iff : Address.valid a ↔ Address.Valid a := by simp [valid, Valid]

def Address.send (a : Address) := a.valid && a.authority.user.isNone

theorem Address.send_iff : Address.send a ↔ Address.Producer a := by
  simp [send, Producer, valid_iff]

def Address.prefer (trusted : Bool) (a : Address) :=
  a.valid && (trusted || a.authority.user.isNone)

theorem Address.prefer_iff : Address.prefer t a ↔ Address.Preferred t a := by
  cases t <;> simp [prefer, Preferred, valid_iff]

def origin (a : Address) : Option Origin := do
  let n ← portNumber a.scheme a.authority.port
  checked a.valid ⟨a.scheme,a.authority.host.toLower,n⟩

theorem origin_iff : origin a = some o ↔ Origin.Of a o := by
  cases o
  simp [origin, Option.bind_eq_some_iff, checked_iff, portNumber_iff, Address.valid_iff, Origin.Of]
  grind

theorem Origin.Of.unique (x : Of a p) (y : Of a q) : p = q :=
  Option.some.inj ((origin_iff.mpr x).symm.trans (origin_iff.mpr y))

def normalize (method raw : String) : Option Uri.Components := do
  let a ← parseAddress raw
  if a.valid then Uri.key (profiles method) a.components else none

theorem normalize_iff : normalize method raw = some c ↔ Normalizes method raw c := by
  simp [normalize, Normalizes, Option.bind_eq_some_iff, parseAddress_iff, Uri.key_iff, Address.valid_iff]

def compareAddresses (level : Comparison) (method : String) (a b : Address) : Option Bool :=
  if a.valid && b.valid then
    Uri.compareTargets .identifier (level.rules method) a.components b.components
  else none

theorem compareAddresses_iff : compareAddresses level method a b = some same ↔ Compares level method a b same := by
  simp [compareAddresses, Compares, Uri.compareTargets_iff, Address.valid_iff, and_assoc]

def consistentNames (a b : Address) (method : String) (distinct : Bool) :=
  !distinct || [Comparison.exact, .syntax, .scheme].all fun level =>
    compareAddresses level method a b != some true

theorem consistentNames_iff : consistentNames a b method d ↔ ConsistentNames a b method d := by
  cases d
  · simp [consistentNames, ConsistentNames]
  simp [consistentNames, ConsistentNames, compareAddresses_iff]
  exact ⟨fun h level => by cases level <;> grind, fun h => ⟨h _, h _, h _⟩⟩

def targetUri (base ref : String) := (Uri.resolve base ref).map Uri.Components.withoutFragment

theorem targetUri_iff : targetUri base ref = some c ↔ TargetUri base ref c := by
  simp [targetUri, TargetUri, Option.map_eq_some_iff, Uri.resolve_iff, eq_comm (a := c)]

def parseHost (s : String) : Option Uri.Authority := do
  let a ← Uri.parseAuthority s
  checked a.user.isNone a

theorem parseHost_iff : parseHost s = some a ↔ Host s a := by
  simp [parseHost, Host, Option.bind_eq_some_iff, Uri.parseAuthority_iff, checked_iff]

def tunnelDestination (s : String) : Option (Uri.Authority × Nat) := do
  let a ← parseHost s
  let text ← a.port
  let n ← Abnf.Decimal.parse text
  checked (!a.host.isEmpty) (a,n)

theorem tunnelDestination_iff :
    tunnelDestination s = some (a,n) ↔ TunnelDestination s a n := by
  simp [tunnelDestination, TunnelDestination, Option.bind_eq_some_iff, parseHost_iff,
    checked_iff, Abnf.Decimal.parse_iff]
  grind

def RequestTarget.allowed (method : String) : RequestTarget → Bool
  | .ordinary c => method != "CONNECT" && c.scheme.isSome && c.fragment.isNone
  | .tunnel s => method == "CONNECT" && (tunnelDestination s).isSome
  | .server => method == "OPTIONS"

theorem RequestTarget.allowed_iff : RequestTarget.allowed m t ↔ RequestTarget.Allowed m t := by
  cases t <;> simp [allowed, Allowed, Option.isSome_iff_exists, ← tunnelDestination_iff, and_assoc]

def hostSource (authority : String) (pseudo : Option String) (headers : Fields) :=
  let xs := values "host" headers
  (parseHost authority).isSome &&
    ((xs == [authority] && pseudo.all (· == authority)) ||
     (xs.isEmpty && pseudo == some authority))

theorem hostSource_iff : hostSource a p fs ↔ HostSource a p fs := by
  cases p <;> simp [hostSource, HostSource, Option.isSome_iff_exists, parseHost_iff, ← values_iff]

def hostFirst (fs : Fields) :=
  (values "host" fs).isEmpty || fs.head?.any (fun f => sameName f.name "host")

theorem hostFirst_iff : hostFirst fs ↔ HostFirst fs := by
  cases fs <;> simp [hostFirst, HostFirst, ← values_iff, sameName_iff]

end Http
