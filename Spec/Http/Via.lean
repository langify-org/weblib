import Http.Connection

/-!
# Via and protocol identifiers (RFC 9110, June 2022, §§7.6.3, 7.8)

The ABNF has two distinct uses of the slash. Protocol versions are
opaque, not decimal numbers. Preserve omitted names and empty ports.
IETF RFC 9110. See THIRD_PARTY_NOTICES.md.
-/
namespace Http

structure Protocol where
  name : String
  version : Option String
  deriving Repr, DecidableEq

def Protocol.Matches (p q : Protocol) : Prop :=
  SameName p.name q.name ∧ p.version = q.version

def Grammar.protocol : Grammar.Rule Protocol :=
  (token.pair (opt (right (char '/') token))).map (fun (n,v) => ⟨n,v⟩)

structure ReceivedProtocol where
  name : Option String
  version : String
  deriving Repr, DecidableEq

def ReceivedProtocol.protocol (r : ReceivedProtocol) : Protocol :=
  ⟨r.name.getD "HTTP", some r.version⟩

structure Via where
  received : ReceivedProtocol
  byName : String
  port : Option String
  comment : Option Grammar.CommentText
  deriving Repr, DecidableEq

namespace Grammar

def received : Rule ReceivedProtocol :=
  ((opt (left token (char '/'))).pair token).map (fun (n,v) => ⟨n,v⟩)

def via : Rule Via :=
  let port : Rule String := (.many (.atom Char.isDigit) : Rule (List Char)).map String.ofList
  ((((left received rws).pair token).pair (opt (right (char ':') port))).pair
      (opt (right rws commentText))).map fun (((p,n),v),c) => ⟨p,n,v,c⟩

end Grammar

namespace Via

def Syntax (role : ListRole) (s : String) := ListOf role {} Grammar.via s

/-- Validate the actually advertised protocol and identity against
the forwarding hop. The pseudonym is chosen for this hop by its sender. -/
structure Hop where
  upstream : Protocol
  real : String
  alias : Option String
  port : Option String
  sensitive : Bool
  deriving Repr, DecidableEq

def Records (h : Hop) (v : Via) : Prop :=
  v.received.protocol.Matches h.upstream ∧
  (v.byName = h.real ∨ (h.sensitive ∧ h.alias = some v.byName)) ∧
  (v.port = none ∨ v.port = h.port)

def PortMeaning (fallback : Option Nat) (infer : Bool) (raw : Option String)
    (result : Option Nat) : Prop :=
  (raw = none ∧ result = if infer then fallback else none) ∨
  (raw = some "" ∧ result = none) ∨
  ∃ s n, raw = some s ∧ Abnf.Decimal.Represents s n ∧ result = some n

inductive Agent where
  | proxy | gatewayRequest | gatewayResponse
  deriving Repr, DecidableEq

/-- Apply optional transformations to existing entries first. The new
entry, if sent, must be last in this ordered history. -/
def Appends (agent : Agent) (hop : Hop) (history : List Via)
    (added : Option Via) (out : List Via) : Prop :=
  (added = none ∧ agent = .gatewayResponse ∧ out = history) ∨
    ∃ v, added = some v ∧ Records hop v ∧ out = history ++ [v]

theorem Appends.required (h : Appends agent hop history added out)
    (must : agent ≠ .gatewayResponse) : ∃ v, out = history ++ [v] ∧ Records hop v := by
  rcases h with h | ⟨v,_,ok,eq⟩
  · exact False.elim (must h.2.1)
  · exact ⟨v,eq,ok⟩

def RemovesComment (v w : Via) : Prop := w = v ∨ w = {v with comment := none}

/-- Portal advice. The privacy policy maps each internal identity to
a public alias and suppresses the port. -/
def Protects (enabled : Bool) (alias : String → Option String) (v w : Via) : Prop :=
  (enabled ∨ alias v.byName = none) ∧ w = v ∨
  enabled = false ∧ ∃ n, alias v.byName = some n ∧
    w = {v with byName := n, port := none}

/-- Metadata for checking the additional recommendation on combining
entries. It is not communicated in the header. -/
structure Entry where
  value : Via
  organization : Nat
  pseudonym : Bool
  deriving Repr, DecidableEq

def Compatible (first e : Entry) : Prop :=
  e.value.received = first.value.received

def Recommended (first e : Entry) : Prop :=
  e.organization = first.organization ∧ e.pseudonym ∧ first.pseudonym

/-- A designated ordered subsequence begins at the first entry. The
Boolean marks subsequent entries to absorb. The unselected members
keep their order, including any that intervene between selected ones. -/
structure Selection where
  prior : List Via
  first : Entry
  rest : List (Entry × Bool)
  deriving Repr, DecidableEq

def Selection.input (s : Selection) :=
  s.prior ++ s.first.value :: s.rest.map (·.1.value)

def Selection.Collapses (s : Selection) (replacement : Via) (out : List Via) : Prop :=
  replacement.received = s.first.value.received ∧
  (∃ e, (e,true) ∈ s.rest) ∧
  (∀ e, (e,true) ∈ s.rest → Compatible s.first e) ∧
  out = s.prior ++ replacement ::
    s.rest.filterMap (fun (e,selected) => if selected then none else some e.value)

def Selection.Advised (s : Selection) : Prop :=
  ∀ e, (e,true) ∈ s.rest → Recommended s.first e

theorem Selection.Collapses.uniform {e : Entry} (h : Selection.Collapses s replacement out)
    (selected : (e,true) ∈ s.rest) : e.value.received = replacement.received :=
  (h.2.2.1 e selected).trans h.1.symm

end Via
end Http
