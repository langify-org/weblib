import Uri.Names

/-! RFC 3986 §§2.4, 3.2.1, 7. Configurable boundaries for producing,
displaying, transporting and consuming URIs. These are separate from
syntax. Parsing an identifier does not authorize a connection. -/
namespace Uri

/-- Credential data never enters this display type. -/
structure Display where
  host : String
  port : Option String
  deriving Repr, DecidableEq

def Shows (raw : String) (out : Display) : Prop :=
  ∃ a, Authority.Describes raw a ∧ out.host = a.host ∧ out.port = a.port

inductive Use where
  | publish (sensitive : Bool)
  | store (encrypted : Bool)

def Password (a : Authority) : Prop :=
  ∃ u, a.user = some u ∧ ∃ pw, (cut ':' u).2 = some pw ∧ pw ≠ ""

def Permits (a : Authority) : Use → Prop
  | .publish sensitive => sensitive = false ∧ ¬ Password a
  | .store encrypted => Password a → encrypted = true

/-- Numeric addresses as returned by the actual resolver, including
implementations accepting other textual forms for IPv4. -/
inductive Address where
  | v4 (value : UInt32)
  | v6 (high low : UInt64)
  deriving DecidableEq, Repr

structure TcpPolicy where
  defaultPort : String → Option Nat
  compatible : String → Nat → Bool
  lookup : String → List Address
  allowed : Address → Bool

def UsesPort (p : TcpPolicy) (scheme : String) (port : Option String) (n : Nat) : Prop :=
  ((port = none ∨ port = some "") ∧ p.defaultPort scheme = some n) ∨
  ∃ s, port = some s ∧ s ≠ "" ∧ Abnf.Decimal.Represents s n

def Contact (p : TcpPolicy) (scheme : String) (a : Authority) : Prop :=
  (∃ n, UsesPort p scheme.toLower a.port n ∧ n ≤ 65535 ∧
    (n < 1024 → p.compatible scheme.toLower n)) ∧
  p.lookup a.host ≠ [] ∧ ∀ ip ∈ p.lookup a.host, p.allowed ip

/-- Every explicit decimal port that passes the TCP policy fits in 16
bits, independently of scheme defaults and the resolver's answers. -/
theorem Contact.port_bound (h : Contact p scheme a) (port : a.port = some s)
    (parsed : Abnf.Decimal.Represents s n) : n ≤ 65535 := by
  have nonempty : s ≠ "" := by intro eq; exact parsed.1 (by rw [eq]; rfl)
  obtain ⟨⟨m, uses, bound, _⟩, _⟩ := h
  rw [port] at uses
  simp [UsesPort, nonempty, ← Abnf.Decimal.parse_iff, Abnf.Decimal.parse_iff.mpr parsed] at uses
  exact uses.symm ▸ bound

theorem Contact.numeric (eq : p.lookup a.host = p.lookup b.host) (ports : a.port = b.port) :
    Contact p scheme a ↔ Contact p scheme b := by simp only [Contact,eq,ports]

inductive Field where
  | user | host | path | query | fragment
  deriving DecidableEq, Repr

/-- Delimiters and restrictions are specific to the consuming backend.
Do not split on a character inside a percent triplet. -/
structure Backend where
  delimiter : Field → Char → Bool
  binary : Field → Bool
  allowed : Field → List UInt8 → Bool

abbrev EncodedField := Field × String
abbrev Payload := Field × List UInt8

def reserved (c : Char) : Bool :=
  Abnf.check grammar "reserved" 64 (by decide +kernel) [c.toNat]

theorem reserved_iff : reserved c ↔ Part "reserved" (String.singleton c) := by
  rw [reserved,Abnf.check_iff]
  simp only [Part,Spells,Abnf.Matches,String.toList_singleton,List.map_cons,List.map_nil]
  rfl

def Backend.parts (p : Backend) (f : Field) (s : String) : List EncodedField :=
  let sep := fun c => reserved c && p.delimiter f c
  (s.splitToList sep).map fun raw => (f,raw)

/-- Scheme and port do not admit percent triplets. Split the remaining
fields before applying the backend's subcomponent rules. -/
def Backend.fields (p : Backend) (c : Components) : List EncodedField :=
  let authorities := c.authority.toList.map Authority.split
  authorities.flatMap (fun a => a.user.toList.flatMap (p.parts .user) ++ [(.host,a.host)]) ++
    (Path.segments c.path).flatMap (p.parts .path) ++
    c.query.toList.flatMap (p.parts .query) ++ c.fragment.toList.flatMap (p.parts .fragment)

inductive Checked (p : Backend) : List EncodedField → List Payload → Prop where
  | empty : Checked p [] []
  | cons : Percent.Decodes raw.toList bytes → (0 ∈ bytes → p.binary f) → p.allowed f bytes →
      Checked p xs ys → Checked p ((f,raw) :: xs) ((f,bytes) :: ys)

theorem Checked.safe (h : Checked p xs ys) :
    ∀ item ∈ ys, (0 ∈ item.2 → p.binary item.1) ∧ p.allowed item.1 item.2 := by
  induction h with
  | empty => simp
  | cons _ nul allowed _ ih =>
    intro item mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨nul,allowed⟩
    · exact ih _ rest

def AcceptsData (p : Backend) (s : String) (out : List Payload) : Prop :=
  ∃ c, Partition s c ∧ Checked p (p.fields c) out

/-- Protocols receive the original encoded components. Only the final
consumer can request the decoded payloads separately. -/
def Transport (s : String) (out : Components) : Prop :=
  Syntax s ∧ out = (split s).withoutFragment

theorem Transport.encoded (h : Transport s out) :
    out.path = (split s).path ∧ out.query = (split s).query ∧ out.fragment = none := by
  rw [h.2]
  exact ⟨rfl,rfl,rfl⟩

end Uri
