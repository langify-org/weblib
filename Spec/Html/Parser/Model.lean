import Html.Tree

/-! Static HTML tree construction (§§13.2.4, 13.2.6.1). Node identifiers
are stable indices, including when a node is moved. Index 0 is the document.
Template contents have their own fragment node. Open elements and active
formatting entries are stored newest first, children in tree order. -/
namespace Html.Parser
open Tokenizer Tree

inductive Namespace where
  | html | math | svg
  deriving Repr, DecidableEq, Inhabited

structure Element where
  name : String
  attrs : List Attribute := []
  ns : Namespace := .html
  deriving Repr, DecidableEq, Inhabited

namespace Element

def is (e : Element) (name : String) : Bool := e.ns == .html && e.name == name

def among (e : Element) (names : List String) : Bool := e.ns == .html && names.contains e.name

def attr (e : Element) (k : String) := (e.attrs.find? (·.name == k)).map Attribute.value

def mathText (e : Element) : Bool :=
  e.ns == .math && e.name ∈ ["mi", "mo", "mn", "ms", "mtext"]

def annotation (e : Element) : Bool := e.ns == .math && e.name == "annotation-xml"

def integration (e : Element) : Bool :=
  (e.ns == .svg && e.name ∈ ["foreignObject", "desc", "title"]) ||
    (e.annotation && (e.attr "encoding").any fun v =>
      asciiKey v ∈ ["text/html", "application/xhtml+xml"])

def boundary (e : Element) : Bool :=
  e.mathText || e.annotation || (e.ns == .svg && e.integration)

def special (e : Element) : Bool :=
  e.boundary || e.among [
    "address", "applet", "area", "article", "aside", "base", "basefont", "bgsound",
    "blockquote", "body", "br", "button", "caption", "center", "col", "colgroup",
    "dd", "details", "dir", "div", "dl", "dt", "embed", "fieldset", "figcaption",
    "figure", "footer", "form", "frame", "frameset", "h1", "h2", "h3", "h4", "h5",
    "h6", "head", "header", "hgroup", "hr", "html", "iframe", "img", "input",
    "keygen", "li", "link", "listing", "main", "marquee", "menu", "meta", "nav",
    "noembed", "noframes", "noscript", "object", "ol", "p", "param", "plaintext",
    "pre", "script", "search", "section", "select", "source", "style", "summary",
    "table", "tbody", "td", "template", "textarea", "tfoot", "th", "thead", "title",
    "tr", "track", "ul", "wbr", "xmp"]

end Element

inductive Payload where
  | document
  | fragment
  | element (e : Element)
  | text (s : String)
  | misc (n : Tree.Node)
  deriving Repr, DecidableEq, Inhabited

abbrev Idx := Nat

structure Node where
  data : Payload
  created : Option Element := none
  parent : Option Idx := none
  children : Array Idx := #[]
  content : Option Idx := none
  deriving Repr, Inhabited

abbrev Arena := Array Node

structure Place where
  parent : Idx
  before : Option Idx := none
  deriving Repr, DecidableEq

namespace Arena

def get (a : Arena) (i : Idx) : Node := a[i]?.getD default

def elem (a : Arena) (i : Idx) : Element :=
  match (get a i).data with
  | .element e => e
  | _ => default

def original (a : Arena) (i : Idx) : Element := (get a i).created.getD (elem a i)

def documentElement (a : Arena) : Option Idx :=
  (get a 0).children.find? fun i => match (get a i).data with
    | .element _ => true
    | _ => false

def target (a : Arena) (i : Idx) := (get a i).content.getD i

def modify (a : Arena) (i : Idx) (f : Node → Node) : Arena := Array.modify a i f

def detach (a : Arena) (i : Idx) : Arena :=
  match (get a i).parent with
  | none => a
  | some p =>
    let a := modify a p fun n => {n with children := n.children.filter (· != i)}
    modify a i fun n => {n with parent := none}

def insertId (cs : Array Idx) (before : Option Idx) (i : Idx) : Array Idx :=
  match before with
  | none => cs.push i
  | some x => cs.insertIdxIfInBounds (cs.idxOf x) i

/-- Attach a fresh or detached node. -/
def attach (a : Arena) (loc : Place) (i : Idx) : Arena :=
  let a := modify a loc.parent fun n => {n with children := insertId n.children loc.before i}
  modify a i fun n => {n with parent := some loc.parent}

def append (a : Arena) (loc : Place) (data : Payload) : Arena :=
  attach (a.push {data}) loc a.size

def previous (a : Arena) (loc : Place) : Option Idx :=
  let cs := (get a loc.parent).children
  let atIdx := loc.before.elim cs.size cs.idxOf
  if atIdx = 0 then none else cs[atIdx - 1]?

/-- Insert at the chosen location, coalescing with the preceding text
node. This also handles text foster-parented immediately before a table. -/
def put (a : Arena) (loc : Place) (c : Char) : Arena :=
  match previous a loc with
  | none => append a loc (.text (String.singleton c))
  | some i =>
    match (get a i).data with
    | .text v => modify a i fun n => {n with data := .text (v.push c)}
    | _ => append a loc (.text (String.singleton c))

end Arena

inductive Mode where
  | leading | inHead | headNoscript | afterHead | inBody | text
  | inTable | tableText | caption | colgroup | tableBody | row | cell
  | inTemplate | afterBody | frameset | afterFrameset | afterAfterBody | afterAfterFrameset
  deriving Repr, DecidableEq, Inhabited

/-- Text and pending table text are temporary modes. Neither is
a valid saved return mode or template insertion mode. -/
def Mode.stable : Mode → Mode
  | .text | .tableText => .inBody
  | m => m

structure Config where
  settings : Settings := {}
  scripting : Bool := false
  context : Option Element := none
  /-- In a fragment the external ancestor chain contributes only a form
  pointer. A context which is itself a form is handled independently. -/
  formAncestor : Bool := false
  deriving Repr

/-- Error tags refer to tree construction. The tokenizer keeps its
own ordered scalar offsets. -/
structure Problem where
  mode : Mode
  reason : String
  deriving Repr, DecidableEq

structure Builder where
  cfg : Config := {}
  mode : Mode := .leading
  original : Mode := .inBody
  leading : Leading := {}
  docMode : DocumentMode := .standards
  arena : Arena := #[{data := .document}]
  stack : List Idx := []
  head : Option Idx := none
  form : Option Idx := none
  active : List (Option Idx) := []
  templates : List Mode := []
  framesetOK : Bool := true
  foster : Bool := false
  acknowledged : Bool := false
  pending : List Char := []
  skipLF : Bool := false
  request : Option TextMode := none
  errors : List Problem := []
  deriving Repr, Inhabited

namespace Builder

def el (b : Builder) (i : Idx) := Arena.elem b.arena i

def top (b : Builder) : Idx := b.stack.headD 0

def current (b : Builder) := b.el b.top

def adjusted (b : Builder) : Element :=
  match b.stack, b.cfg.context with
  | [_], some context => context
  | _, _ => b.current

def go (b : Builder) (m : Mode) := {b with mode := m}

def err (b : Builder) (reason := "unexpected token") :=
  {b with errors := ⟨b.mode, reason⟩ :: b.errors}

def noFrames (b : Builder) := {b with framesetOK := false}

def pop (b : Builder) := {b with stack := b.stack.drop 1}

def has (b : Builder) (name : String) : Bool := b.stack.any fun i => (b.el i).is name

def place (b : Builder) (overrideTarget : Option Idx := none) : Place :=
  let p := overrideTarget.getD b.top
  let normal (i : Idx) : Place := {parent := Arena.target b.arena i}
  if b.foster && (b.el p).among ["table", "tbody", "tfoot", "thead", "tr"] then
    match b.stack.dropWhile (fun i => !(b.el i).among ["template", "table"]) with
    | [] => normal (b.stack.getLast?.getD 0)
    | i :: rest =>
      if (b.el i).is "template" then normal i
      else match (Arena.get b.arena i).parent with
      | some parent => ⟨parent, some i⟩
      | none => normal (rest.headD 0)
  else normal p

def write (b : Builder) (c : Char) :=
  let loc := b.place
  if loc.parent == 0 then b else {b with arena := Arena.put b.arena loc c}

def misc (b : Builder) (n : Tree.Node) (parent : Option Idx := none) :=
  let loc := parent.elim b.place (fun i => Place.mk i none)
  {b with arena := Arena.append b.arena loc (.misc n)}

def push (b : Builder) (e : Element) : Builder :=
  let loc := b.place
  let i := b.arena.size
  let a := if loc.parent == 0 && (Arena.documentElement b.arena).isSome then
      b.arena.push {data := .element e}
    else Arena.append b.arena loc (.element e)
  let a := if e.is "template" then
      Arena.modify (a.push {data := .fragment}) i (fun n => {n with content := some (i + 1)})
    else a
  {b with arena := a, stack := i :: b.stack}

def insert (b : Builder) (name : String) (attrs : List Attribute := []) :=
  b.push {name, attrs}

def mergeAttrs (b : Builder) (i : Idx) (attrs : List Attribute) : Builder :=
  let e := b.el i
  let added := attrs.filter fun a => !(e.attrs.any (·.name == a.name))
  {b with arena := Arena.modify b.arena i fun n =>
    {n with data := .element {e with attrs := e.attrs ++ added}}}

end Builder
end Html.Parser
