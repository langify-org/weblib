import Html.Parser.Stack
import Html.Parser.Svg

/-! HTML §§13.2.6 and 13.2.6.5. Dispatcher and foreign-content rules.
Qualified attribute spellings are kept in the arena. expandedName gives
their namespace and local name, including the exceptional xmlns case. -/
namespace Html.Parser
open Tokenizer (Token)

def expandedName (ns : Namespace) (key : String) : Option String × String :=
  if ns == .html then (none, key)
  else if key == "xmlns" then (some "xmlns", key)
  else if key ∈ ["xlink:actuate", "xlink:arcrole", "xlink:href", "xlink:role", "xlink:show",
                 "xlink:title", "xlink:type", "xml:lang", "xml:space", "xmlns:xlink"] then
    (some (key.takeWhile (· != ':')).toString, ((key.dropWhile (· != ':')).drop 1).toString)
  else (none, key)

def adjust (ns : Namespace) (name : String) (attrs : List Attribute) : Element :=
  let convert (key : String) :=
    match ns with
    | .math => if key == "definitionurl" then "definitionURL" else key
    | .svg => Svg.attrName key
    | .html => key
  {ns, name := if ns == .svg then Svg.tag name else name,
   attrs := attrs.map fun a => {a with name := convert a.name}}

def useHtml (e : Element) (t : Token) : Bool :=
  e.ns == .html || match t with
    | .eof => true
    | .char _ => e.mathText || e.integration
    | .start n .. => e.integration || (e.mathText && n != "mglyph" && n != "malignmark") ||
        (e.annotation && n == "svg")
    | _ => false

def breakout : Token → Bool
  | .start name attrs _ =>
    name ∈ ["b", "big", "blockquote", "body", "br", "center", "code", "dd", "div", "dl",
      "dt", "em", "embed", "h1", "h2", "h3", "h4", "h5", "h6", "head", "hr", "i", "img",
      "li", "listing", "menu", "meta", "nobr", "ol", "p", "pre", "ruby", "s", "small",
      "span", "strong", "strike", "sub", "sup", "table", "tt", "u", "ul", "var"] ||
    (name == "font" && attrs.any (fun a => a.name ∈ ["color", "face", "size"]))
  | .stop name => name ∈ ["br", "p"]
  | _ => false

namespace Builder

def foreignElement (b : Builder) (ns : Namespace) (name : String) (attrs : List Attribute)
    (slash : Bool) : Builder :=
  let e := adjust ns name attrs
  let url := if ns == .math then "http://www.w3.org/1998/Math/MathML" else "http://www.w3.org/2000/svg"
  let b := if (e.attr "xmlns").any (· != url) then b.err "namespace" else b
  let b := if (e.attr "xmlns:xlink").any (· != "http://www.w3.org/1999/xlink") then b.err "xlink" else b
  let t := b.push e
  if slash then {t.pop with acknowledged := true} else t

/-- A left result is a new state in which to apply HTML insertion rules
to this same token. A right result has already processed the token. -/
def foreignStep (b : Builder) (t : Token) : Sum Builder Builder :=
  if useHtml b.adjusted t then .inl b
  else if breakout t then
    let stack := b.stack.dropWhile fun i =>
      let e := b.el i
      !(e.ns == .html || e.integration || e.mathText)
    .inl {b.err "foreign breakout" with stack}
  else match t with
    | .char '\x00' => .inr (b.err.write '�')
    | .char c => .inr ((if Syntax.whitespace c then b else b.noFrames).write c)
    | .comment v => .inr (b.misc (.comment v))
    | .instruction n d => .inr (b.misc (.instruction n d))
    | .doctype _ => .inr b.err
    | .start n a flag => .inr (b.foreignElement b.adjusted.ns n a flag)
    | .stop n =>
      let b := if asciiKey b.current.name == n then b else b.err
      let rest := b.stack.dropWhile fun i =>
        (b.el i).ns != .html && asciiKey (b.el i).name != n
      match rest with
      | [] => .inl b
      | i :: is => if (b.el i).ns == .html then .inl b else .inr {b with stack := is}
    | .eof => .inl b

theorem foreign_closed_stack (b : Builder) (ns : Namespace) (n : String) (attrs : List Attribute) :
    (b.foreignElement ns n attrs true).stack = b.stack := by
  simp [foreignElement, pop, push]
  repeat' split
  all_goals rfl

end Builder
end Html.Parser
