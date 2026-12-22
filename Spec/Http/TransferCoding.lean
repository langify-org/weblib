import Http.Quality
import Http.Connection
import Http.Recovery

/-!
# Transfer coding and TE (RFC 9110, June 2022, §10.1.4)

Transfer coding parameters admit BWS unlike media type parameters.
Keep both gaps on the wire. The TE grammar overlaps on trailers and
a final q parameter. Expose all readings and give the control meanings
priority in a separate interpretation profile.
IETF RFC 9110. See THIRD_PARTY_NOTICES.md.
-/
namespace Http

structure TransferParameter where
  name : String
  before : String
  after : String
  value : ParameterValue
  deriving Repr, DecidableEq

structure TransferCoding where
  name : String
  parameters : List TransferParameter
  deriving Repr, DecidableEq

structure TransferCoding.Value where
  name : String
  parameters : List (String × String)
  deriving Repr, DecidableEq

def TransferParameter.Interprets (p : TransferParameter) (out : String × String) : Prop :=
  Space.Interprets .bad p.before "" ∧ Space.Interprets .bad p.after "" ∧
    out = (p.name.toLower,p.value.text)

def TransferCoding.Interprets (c : TransferCoding) (out : TransferCoding.Value) : Prop :=
  out.name = c.name.toLower ∧ Each TransferParameter.Interprets c.parameters out.parameters

def TransferCoding.Producer (c : TransferCoding) : Prop :=
  ∀ p ∈ c.parameters, p.before = "" ∧ p.after = ""

inductive TE.Member where
  | trailers
  | coding (c : TransferCoding) (weight : Option Quality.Wire)
  deriving Repr, DecidableEq

namespace Grammar

def transferParameter : Rule TransferParameter :=
  (((token.pair (left ows (char '='))).pair ows).pair value).map fun (((n,b),a),v) =>
    ⟨n,String.ofList b,String.ofList a,v⟩

def transferCoding : Rule TransferCoding :=
  (token.pair (right ows (right (char ';') (right ows transferParameter))).many).map
    (fun (n,ps) => ⟨n,ps⟩)

def teMember : Rule TE.Member :=
  ((insensitive "trailers").map (fun _ => TE.Member.trailers)).alt
    ((transferCoding.pair (opt weight)).map (fun (c,q) => .coding c q))

end Grammar

namespace TE

def Syntax (role : ListRole) (s : String) := ListOf role {} Grammar.teMember s

inductive Capability where
  | trailers
  | accepts (value : TransferCoding.Value) (quality : Quality)
  deriving Repr, DecidableEq

def Member.Interprets : Member → Capability → Prop
  | .trailers, .trailers => True
  | .coding c w, .accepts v q =>
    c.Interprets v ∧ v.name ≠ "trailers" ∧ (∀ p ∈ v.parameters, p.1 ≠ "q") ∧
    ((w = none ∧ q = 1000) ∨ ∃ raw, w = some raw ∧ raw.Represents q)
  | _, _ => False

def Reads (role : ListRole) (s : String) (caps : List Capability) : Prop :=
  ∃ xs, Syntax role s xs ∧ Each Member.Interprets xs caps

/-- For any generated TE field, even the empty list. HTTP/1.1 adds
further protocol-specific rules for chunked. -/
def Producer (options : List String) (xs : List Member) : Prop :=
  Names "te" options ∧ ∀ c w, .coding c w ∈ xs → c.Producer

def Retains (caps : List Capability) : Prop := .trailers ∈ caps

end TE
end Http
