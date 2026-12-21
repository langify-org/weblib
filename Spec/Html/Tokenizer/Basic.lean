import Html.Reference
import Html.Attributes
import Html.NameState

/-!
HTML §13.2.5. An input step consumes one scalar and, for a recognized
lookahead or a reference, part of the following suffix. Reconsumption is
a call to the next state on the same character. Positions are zero-based
scalar offsets in the preprocessed input. Tokens and errors accumulate in
reverse order. The caller supplies the adjusted current node context.
-/
namespace Html.Tokenizer

structure Doctype where
  name : Option String := none
  publicId : Option String := none
  systemId : Option String := none
  quirks : Bool := false
  deriving Repr, DecidableEq

inductive Token where
  | char (c : Char)
  | start (name : String) (attrs : List Attribute) (slash : Bool)
  | stop (name : String)
  | comment (s : String)
  | instruction (target data : String)
  | doctype (d : Doctype)
  | eof
  deriving Repr, DecidableEq

inductive TagMode where
  | name | beforeAttr | attrName | afterName | beforeValue
  | quoted (q : Char) | bare | afterQuoted | slash
  deriving Repr, DecidableEq

inductive CommentMode where
  | bogus | start | startDash | body | lt | bang | bangDash | bangDashDash
  | endDash | closing | endBang
  deriving Repr, DecidableEq

inductive DocMode where
  | start | beforeName | name | afterName | bogus
  | keyword (pub : Bool) | beforeId (pub : Bool) | quoted (pub : Bool) (q : Char)
  | afterPublic | betweenIds | afterSystem
  deriving Repr, DecidableEq

inductive TextMode where
  | data | rcdata | rawtext | plaintext | script
  | escaped | escapedDash | escapedDashDash
  | doubleEscaped | doubleDash | doubleDashDash
  | escapeStart | escapeStartDash | doubleStart | doubleLess | doubleEnd
  deriving Repr, DecidableEq

inductive Mode where
  | text (m : TextMode) | less (m : TextMode) | endOpen (m : TextMode) | endName (m : TextMode)
  | tag (m : TagMode) | markup | comment (m : CommentMode) | doc (m : DocMode)
  | cdata | bracket | cdataEnd
  | piOpen | piTarget | piAfter | piData | piQuestion
  deriving Repr, DecidableEq

structure Tag where
  closing : Bool := false
  name : String := ""
  attrs : List Attribute := []  -- reverse order
  current : Attribute := ⟨"", ""⟩
  discard : Bool := false
  deriving Repr

structure Diagnostic where
  offset : Nat
  code : String
  deriving Repr, DecidableEq

structure State where
  mode : Mode := .text .data
  lastStart : Option String := none
  foreignContent : Bool := false
  tag : Tag := {}
  doc : Doctype := {}
  buf : String := ""
  target : String := ""
  tokens : List Token := []
  errors : List Diagnostic := []
  pos : Nat := 0
  deriving Repr

def space (c : Char) : Bool := c ∈ [' ', '\n', '\t', '\x0c']

namespace State

def go (s : State) (mode : Mode) := { s with mode }

def err (s : State) (code : String) :=
  { s with errors := ⟨s.pos, code⟩ :: s.errors }

def emit (s : State) (t : Token) := { s with tokens := t :: s.tokens }

def put (s : State) (c : Char) := s.emit (.char c)

def write (s : State) (cs : List Char) := cs.foldl put s

def push (s : State) (c : Char) := { s with buf := s.buf.push c }

def add (s : State) (str : String) := { s with buf := s.buf ++ str }

def setBuf (s : State) (str : String) := { s with buf := str }

def outlined (s : State) (t : Token) := (s.emit t).go (.text .data)

def finishTag (s : State) (slash := false) : State :=
  if s.tag.closing then
    let s := if s.tag.attrs.isEmpty then s else s.err "end-tag-with-attributes"
    let s := if slash then s.err "end-tag-with-trailing-solidus" else s
    s.outlined (.stop s.tag.name)
  else
    { s.outlined (.start s.tag.name s.tag.attrs.reverse slash) with lastStart := some s.tag.name }

def finishAttr (s : State) : State :=
  let t := s.tag
  if t.discard then s else { s with tag := { t with attrs := t.current :: t.attrs } }

def finishName (s : State) : State :=
  if s.tag.current.name ∈ s.tag.attrs.map Attribute.name then
    { s.err "duplicate-attribute" with tag := { s.tag with discard := true } }
  else s

def value (s : State) (v : String) :=
  let a := s.tag.current
  { s with tag := { s.tag with current := { a with value := a.value ++ v } } }

def attrChar (s : State) (c : Char) :=
  let s := match NameState.error? c with
    | some .unexpectedNull => s.err "unexpected-null-character"
    | some .unexpectedCharacter => s.err "unexpected-character-in-attribute-name"
    | none => s
  let a := s.tag.current
  { s with mode := .tag .attrName, tag := { s.tag with current := { a with name := a.name.push (tokenChar c) } } }

end State

abbrev Reader := Bool → List Char → Reference.Result

/-- Number of *additional* characters consumed after the current one. -/
structure Move where
  state : State
  extra : Nat := 0

def one (s : State) : Move := {state := s}

def reference (read : Reader) (s : State) (attr : Bool) (cs : List Char) : Move :=
  let r := read attr cs
  let errors := r.faults.foldl (fun es f => ⟨s.pos + 1 + r.used, f.code⟩ :: es) s.errors
  let t := if attr then s.value (String.ofList r.chars) else s.write r.chars
  ⟨{ t with errors }, r.used⟩

end Html.Tokenizer
