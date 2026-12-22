import Http.Date

/-!
# Audience language (RFC 9110, June 2022, §§8.5–8.5.1)

Use the grammar of RFC 5646 §2.1. Syntactic well-formedness does not
assert registration or a content inspection result. Tags used as labels
retain the original spelling. See THIRD_PARTY_NOTICES.md for rights.
-/
namespace Http

namespace Grammar

/-- A bounded repetition with exactly one choice for each count. -/
def upto (p : Rule α) : Nat → Rule (List α)
  | 0 => .pure []
  | n+1 => (.pure [] : Rule (List α)).alt ((p.pair (upto p n)).map fun (x,xs) => x :: xs)

def bounded (p : Rule α) (least extra : Nat) : Rule (List α) :=
  ((fixed p least).pair (upto p extra)).map (fun (xs,ys) => xs ++ ys)

def languageTag : Rule Unit :=
  let alpha : Rule Char := .atom Char.isAlpha
  let alnum : Rule Char := .atom Char.isAlphanum
  let hyphen := char '-'
  let after := fun {α : Type} (p : Rule α) => right hyphen p
  let short := left (bounded alpha 2 1) (upto (after (fixed alpha 3)) 3)
  let language := short.alt (bounded alpha 4 4)
  let script := fixed alpha 4
  let region := (fixed alpha 2).alt (fixed (.atom Char.isDigit) 3)
  let variant := (bounded alnum 5 3).alt ((.atom Char.isDigit : Rule Char).pair (fixed alnum 3) |>.map
    (fun (x,xs) => x :: xs))
  let singleton : Rule Char := .atom (fun c => c.isAlphanum && c.toLower != 'x')
  let extension := right singleton (plus (after (bounded alnum 2 6)))
  let privateUse := right (insensitive "x") (plus (after (bounded alnum 1 7)))
  let stem := left (left language (opt (after script))) (opt (after region))
  let tags := left (left stem (after variant).many) (after extension).many
  ((left tags (opt (after privateUse))).map (fun _ => ())).alt (privateUse.map fun _ => ())

end Grammar

namespace Language

/-- The other grandfathered tags are already members of the regular
language. This finite set accounts for the irregular spellings. -/
def irregular := ["en-gb-oed","i-ami","i-bnn","i-default","i-enochian","i-hak","i-klingon",
  "i-lux","i-mingo","i-navajo","i-pwn","i-tao","i-tay","i-tsu","sgn-be-fr","sgn-be-nl","sgn-ch-de"]

def Tag (s : String) : Prop := Grammar.Reads Grammar.languageTag s () ∨ s.toLower ∈ irregular

def Same (a b : String) := Tag a ∧ Tag b ∧ a.toLower = b.toLower

def Syntax (role : ListRole) (raw : String) (names : List String) : Prop :=
  ListOf role {} Grammar.token raw names ∧ ∀ t ∈ names, Tag t

inductive Audience where
  | all
  | named (tags : List String)
  deriving Repr, DecidableEq

/-- The default on absence differs from a present zero-member list.
No media-type or content-language inference is involved. -/
def Describes (role : ListRole) (fs : Fields) : Audience → Prop
  | .all => Selects "content-language" fs []
  | .named tags => ∃ raw,
    Combines (fun _ => true) true " " "content-language" fs (.combined raw) ∧ Syntax role raw tags

end Language
end Http
