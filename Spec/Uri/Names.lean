import Uri.Comparison

/-! RFC 3986 §§3.1, 3.2.2, 3.5, 4.5. A scheme registry, IDNA
conversion, media-type interpretation and human completion heuristics
are inputs to generic URI processing. -/
namespace Uri

abbrev Registry := String → Option (Components → Bool)

def SchemeName (s : String) := Part "scheme" s ∧ s.toLower = s

/-- A scheme receives all primary components, with its canonical name.
The scheme-specific restriction can only narrow absolute syntax. -/
def Admitted (registry : Registry) (raw : String) (target : Components) : Prop :=
  Syntax raw ∧ ∃ name, (split raw).scheme = some name ∧
    target = {(split raw).withoutFragment with scheme := some name.toLower} ∧
    SchemeName name.toLower ∧ Absolute target.render ∧
    ∃ accept, registry name.toLower = some accept ∧ accept target

theorem Admitted.primary (h : Admitted r raw t) : t.fragment = none ∧ Absolute t.render := by
  obtain ⟨_,_,_,rfl,_,abs,_⟩ := h
  exact ⟨rfl,abs⟩

/-- The context must allow short-lived, human-facing completion. -/
structure Hint where
  base : Option String
  durable : Bool
  guess : String → Option String

def Completes (ctx : Hint) (raw result : String) : Prop :=
  ctx.base = none ∧ ctx.durable = false ∧
  Part "relative-ref" raw ∧ (split raw).authority = none ∧ (split raw).path ≠ "" ∧
  (split raw).path.toList.head? ≠ some '/' ∧ ctx.guess raw = some result ∧ Syntax result

/-- A representation can leave a secondary resource undefined. -/
abbrev Interpret := String → String → Option String

def Meaning (media : Interpret) (types : List String) (fragment secondary : String) : Prop :=
  Fragment fragment ∧
  (∃ t ∈ types, media t fragment = some secondary) ∧
  ∀ t ∈ types, ∀ x, media t fragment = some x → x = secondary

theorem Meaning.unique (h : Meaning media ts f x) (k : Meaning media ts f y) : x = y := by
  obtain ⟨t,mem,eq⟩ := h.2.1
  exact k.2.2 t mem _ eq

def RegisteredText (raw name : String) : Prop :=
  ∃ bs, Percent.Decodes raw.toList bs ∧ name.toUTF8 = bs.toByteArray

/-- A DNS name has nonempty ASCII labels. Permit one terminal root dot.
The IDNA implementation supplies additional DNS length and mapping rules. -/
def AlphaNum (c : Char) : Prop := c.isAlpha ∨ c.isDigit

def Label (s : String) : Prop :=
  (∃ c, s.toList.head? = some c ∧ AlphaNum c) ∧
  (∃ c, s.toList.getLast? = some c ∧ AlphaNum c) ∧
  ∀ c ∈ s.toList, AlphaNum c ∨ c = '-'

def labels (name : String) : List String :=
  let parts := name.splitOn "."
  if name.endsWith "." then parts.dropLast else parts

def DnsName (s : String) : Prop :=
  s.length ≤ 255 ∧ labels s ≠ [] ∧ ∀ label ∈ labels s, Label label

abbrev Idna := String → Option String

inductive Destination where
  | v4 (s : String)
  | v6 (s : String)
  | unsupported
  | dns (ascii : String)
  deriving Repr, DecidableEq

/-- The generic resolver knows IPv4 and IPv6 only. An unknown literal
format is distinct from a grammar error. A DNS lookup only sees ASCII. -/
def ForDns (idna : Idna) (raw : String) : Destination → Prop
  | .v4 s => Classifies raw .ipv4 ∧ raw = s
  | .v6 s => Classifies raw .ipv6 ∧ (literalBody raw).toLower = s
  | .unsupported => Classifies raw .future
  | .dns s => Classifies raw .name ∧ ∃ name, RegisteredText raw name ∧
      idna name = some s ∧ DnsName s

end Uri
