import Http.Via

/-!
# Identification fields (RFC 9110, June 2022, §§10.1.2, 10.1.5, 10.2.4)

The From grammar is the intersection of RFC 5322 §§3.2, 3.4 and 4
with HTTP field values. This removes folding, obsolete control octets
and non-ASCII text. Recipients can read obsolete mailbox syntax. No
delivery or association with a particular human is inferred from syntax.
IETF RFCs 9110 and 5322. See THIRD_PARTY_NOTICES.md.
-/
namespace Http

namespace Grammar

/-- Initially optional CFWS. After the HTTP and ASCII checks any run
of WSP and comments has an RFC 5322 CFWS reading, or is empty. -/
def mailPad : Rule Unit :=
  (((.atom wsp : Rule Char).map (fun _ => ())).alt (comment.map fun _ => ())).many.map fun _ => ()

def mailAtomChar (c : Char) : Bool :=
  (tchar c && c != '.') || "/=?{}".toList.contains c

/-- The atext alphabet omits dot from tchar and adds five characters.
Successive atext characters in a phrase can always form one word. -/
def mailbox (obsolete : Bool) : Rule Unit :=
  let pad := fun (p : Rule Unit) => right mailPad (left p mailPad)
  let punct := fun c => (char c).map (fun _ => ())
  let letter := (.atom mailAtomChar : Rule Char).map (fun _ => ())
  let atom := (plus letter).map (fun _ => ())
  let quote := quoted.map (fun _ => ())
  let dotted := fun (item : Rule Unit) => left item (right (char '.') item).many
  let word := letter.alt quote
  let tail := if obsolete then (word.alt (punct '.')).alt
      (((.atom wsp : Rule Char).map (fun _ => ())).alt (comment.map fun _ => ()))
    else right mailPad word
  let phrase := right mailPad (left word tail.many)
  let dtext : Rule Char := .atom fun c =>
    (wsp c || fieldVChar c) && !"[]\\".toList.contains c
  let literalText := if obsolete then dtext.alt pairChar else dtext
  let bracket := right (char '[') (right literalText.many (punct ']'))
  let domain := (if obsolete then dotted (pad atom) else pad (dotted atom)).alt (pad bracket)
  let lhs := if obsolete then dotted (pad (atom.alt quote))
    else pad ((dotted atom).alt quote)
  let addr := right lhs (right (char '@') domain)
  let node := right (char '@') domain
  let skip := right mailPad (punct ',')
  let more := right (char ',') (right mailPad (opt node))
  let route := right skip.many (right mailPad (right node (right more.many (punct ':'))))
  let routed := if obsolete then right (opt route) addr else addr
  let angle := pad (right (char '<') (left routed (char '>')))
  addr.alt (right (opt phrase) angle)

end Grammar

namespace From

def Mailbox (obsolete : Bool) (s : String) : Prop :=
  NewFieldValue s ∧ Grammar.Reads (Grammar.mailbox obsolete) s ()

def Syntax (s : String) : Prop := Mailbox true s

def UserConsent (configured : Bool) (field : Option String) : Prop :=
  field.isSome → configured

/-- Deliberately separate advice. A robot lacking explicit configuration
can expose a conflict between these two recommendations. -/
def Contact (robot : Bool) (controlled : String → Bool) (field : Option String) : Prop :=
  robot → ∃ address, field = some address ∧ Mailbox false address ∧ controlled address

def ServerAdvice (accessControl authentication : Bool) : Prop :=
  accessControl = false ∧ authentication = false

end From

structure Product where
  name : String
  version : Option String
  deriving Repr, DecidableEq

inductive AgentItem where
  | product (p : Product)
  | comment (c : Grammar.CommentText)
  deriving Repr, DecidableEq

structure Software where
  first : Product
  rest : List AgentItem
  deriving Repr, DecidableEq

def Grammar.product : Grammar.Rule Product := protocol.map fun p => ⟨p.name,p.version⟩

def Grammar.software : Grammar.Rule Software :=
  let item := (product.map AgentItem.product).alt (commentText.map AgentItem.comment)
  (product.pair (right rws item).many).map (fun (p,ps) => ⟨p,ps⟩)

namespace Software

def Syntax (s : String) (info : Software) : Prop := Grammar.Reads Grammar.software s info

def products (s : Software) : List Product :=
  s.first :: s.rest.filterMap fun
    | .product p => some p
    | .comment _ => none

/-- The ordering convention is not a condition of parsing. -/
def Ordered (rank : Product → Nat) (s : Software) : Prop :=
  s.products.Pairwise fun a b => rank b ≤ rank a

inductive Sender where
  | userAgent | server
  deriving Repr, DecidableEq

def Includes (sender : Sender) (disabled : Bool) (field : Option Software) : Prop :=
  sender = .userAgent → disabled = false → field.isSome

/-- External product knowledge is needed to check these properties.
The producer rule excludes e.g. advertising inside a product identifier. -/
def Producer (essential : Product → Bool) (info : Software) : Prop :=
  ∀ p ∈ info.products, essential p

def UserAdvice (versionOnly : String → Bool) (own : Product → Bool) (info : Software) : Prop :=
  ∀ p ∈ info.products, own p ∧ ∀ v, p.version = some v → versionOnly v

def Detail (coarse thirdParty : Product → Bool) (limit : Nat) (info : Software) : Prop :=
  (∀ p ∈ info.products, coarse p) ∧ info.products.countP thirdParty ≤ limit

end Software
end Http
