import Html.Parser.Formatting
import Html.Parser.Head
import Html.Parser.Foreign

/-! HTML §13.2.6.4.7. The body rules can also be invoked from
other insertion modes without changing the current mode. -/
namespace Html.Parser
open Tokenizer (Token)

def blockNames := ["address", "article", "aside", "blockquote", "center", "details", "dialog",
  "dir", "div", "dl", "fieldset", "figcaption", "figure", "footer", "header", "hgroup",
  "main", "menu", "nav", "ol", "search", "section", "summary", "ul"]

def headings := ["h1", "h2", "h3", "h4", "h5", "h6"]
def tableParts := ["caption", "col", "colgroup", "tbody", "td", "tfoot", "th", "thead", "tr"]

def hidden (a : List Attribute) : Bool :=
  a.any fun x => x.name == "type" && asciiKey x.value == "hidden"

namespace Builder

def templateContents (b : Builder) : Bool :=
  b.has "template" || b.cfg.context.any (·.is "template")

def checkEnd (b : Builder) : Builder :=
  if b.stack.all (fun i => (b.el i).among ["dd", "dt", "li", "optgroup", "option", "p", "rb",
      "rp", "rt", "rtc", "tbody", "td", "tfoot", "th", "thead", "tr", "body", "html"])
    then b else b.err "unclosed elements"

def endScoped (b : Builder) (n : String) (scope := Scope.ordinary)
    (except : Option String := none) : Builder :=
  if !b.inScope n scope then b.err
  else
    let t := b.implied (.normal except)
    (if t.current.is n then t else t.err).close n

def startItem (b : Builder) (name : String) (attrs : List Attribute) : Builder :=
  let names := if name == "li" then ["li"] else ["dd", "dt"]
  let item := b.stack.find? fun i =>
    let e := b.el i
    e.among names || (e.special && !e.among ["address", "div", "p"])
  let t := match item with
    | none => b
    | some i =>
      let e := b.el i
      if !e.among names then b
      else
        let s := b.implied (.normal (some e.name))
        (if s.top == i then s else s.err).close e.name
  t.noFrames.closeIfP.insert name attrs

def startForm (b : Builder) (attrs : List Attribute) : Builder :=
  if b.form.isSome && !b.templateContents then b.err
  else
    let s := b.closeIfP.insert "form" attrs
    if b.templateContents then s else {s with form := some s.top}

def endForm (b : Builder) : Builder :=
  if b.templateContents then b.endScoped "form"
  else
    let t := {b with form := none}
    match b.form with
    | none => t.err
    | some i =>
      if !b.sees (· == i) then t.err
      else
        let s := t.implied
        {(if s.top == i then s else s.err) with stack := s.stack.erase i}

def bodyElement (b : Builder) : Option Idx :=
  b.stack.reverse[1]?.filter fun i => (b.el i).is "body"

def startFrameset (b : Builder) (attrs : List Attribute) : Builder :=
  match b.bodyElement with
  | none => b.err
  | some i =>
    if !b.framesetOK then b.err
    else
      let t := {b.err with arena := Arena.detach b.arena i, stack := b.stack.reverse.take 1}
      (t.insert "frameset" attrs).go .frameset

def optionStart (b : Builder) (name : String) (attrs : List Attribute) : Builder :=
  let t := if b.inScope "select" then
      let except := if name == "option" then some "optgroup" else none
      let s := b.implied (.normal except)
      if s.inScope "option" || (name == "optgroup" && s.inScope "optgroup") then s.err else s
    else if b.current.is "option" then b.pop else b
  t.reconstruct.insert name attrs

def bodyStart (b : Builder) (n : String) (a : List Attribute) (flag : Bool) : Builder :=
  if metadataNames.contains n then b.startMeta n a
  else if blockNames.contains n || n == "p" then b.closeIfP.insert n a
  else if headings.contains n then
    let s := b.closeIfP
    (if s.current.among headings then s.err.pop else s).insert n a
  else if formattingNames.contains n then b.startFormatting n a
  else if tableParts.contains n then b.err
  else match n with
  | "html" => b.startHtml a
  | "body" => match b.bodyElement with
    | none => b.err
    | some i => if b.has "template" then b.err else b.err.noFrames.mergeAttrs i a
  | "frameset" => b.startFrameset a
  | "frame" | "head" => b.err
  | "pre" | "listing" => {b.closeIfP.noFrames.insert n a with skipLF := true}
  | "form" => b.startForm a
  | "li" | "dd" | "dt" => b.startItem n a
  | "plaintext" => {b.closeIfP.insert n a with request := some .plaintext}
  | "button" =>
    let s := if b.inScope n then b.err.implied.close n else b
    s.reconstruct.noFrames.insert n a
  | "applet" | "marquee" | "object" => (b.reconstruct.insert n a).mark.noFrames
  | "table" =>
    let t := if b.docMode == .quirks then b else b.closeIfP
    (t.insert n a).noFrames.go .inTable
  | "area" | "br" | "embed" | "img" | "keygen" | "wbr" => b.reconstruct.noFrames.void n a
  | "image" => b.err.reconstruct.noFrames.void "img" a
  | "input" =>
    if b.cfg.context.any (·.is "select") then b.err
    else
      let s := if b.inScope "select" then b.err.close "select" else b
      let s := s.reconstruct.void n a
      if hidden a then s else s.noFrames
  | "param" | "source" | "track" => b.void n a
  | "hr" =>
    let s := b.closeIfP
    let s := if s.inScope "select" then
        let t := s.implied
        if t.inScope "option" || t.inScope "optgroup" then t.err else t
      else s
    s.noFrames.void n a
  | "textarea" => {b.noFrames.beginText n a .rcdata with skipLF := true}
  | "xmp" => b.closeIfP.reconstruct.noFrames.beginText n a .rawtext
  | "iframe" => b.noFrames.beginText n a .rawtext
  | "noembed" => b.beginText n a .rawtext
  | "noscript" => if b.cfg.scripting then b.beginText n a .rawtext else b.reconstruct.insert n a
  | "select" =>
    if b.cfg.context.any (·.is "select") then b.err
    else if b.inScope n then b.err.close n else b.reconstruct.noFrames.insert n a
  | "option" | "optgroup" => b.optionStart n a
  | "rb" | "rtc" | "rp" | "rt" =>
    let item := n == "rp" || n == "rt"
    let s := if b.inScope "ruby" then
        let t := b.implied (.normal (if item then some "rtc" else none))
        if t.current.is "ruby" || (item && t.current.is "rtc") then t else t.err
      else b
    s.insert n a
  | "math" => b.reconstruct.foreignElement .math n a flag
  | "svg" => b.reconstruct.foreignElement .svg n a flag
  | _ => b.reconstruct.insert n a

def bodyEnd (b : Builder) (n : String) : Builder :=
  if formattingNames.contains n then b.adopt n
  else if blockNames.contains n || n ∈ ["button", "listing", "pre", "select"] then b.endScoped n
  else if headings.contains n then
    let isHeading := fun i => (b.el i).among headings
    if !b.sees isHeading then b.err
    else
      let t := b.implied
      (if t.current.is n then t else t.err).through isHeading
  else match n with
  | "template" => b.endTemplate
  | "body" | "html" =>
    if !b.inScope "body" then b.err
    else if n == "body" then b.checkEnd.go .afterBody
    else if b.cfg.context.isSome then b.checkEnd.err.go .afterBody else b.checkEnd.go .afterAfterBody
  | "form" => b.endForm
  | "p" => (if b.inScope "p" .button then b else b.err.insert "p").closeP
  | "li" => b.endScoped n .listItem (some n)
  | "dd" | "dt" => b.endScoped n .ordinary (some n)
  | "applet" | "marquee" | "object" => if b.inScope n then (b.endScoped n).clear else b.err
  | "br" => b.err.reconstruct.noFrames.void "br" []
  | _ => b.inBodyEnd n

def bodyChar (b : Builder) (c : Char) : Builder :=
  if c == '\x00' then b.err
  else
    let t := b.reconstruct.write c
    if Syntax.whitespace c then t else t.noFrames

def templateEOF (b : Builder) : Action :=
  if !b.templates.isEmpty && b.has "template" then .retry (b.closeTemplate true) else .done b

def bodyStep (b : Builder) : Token → Action
  | .char c => .done (b.bodyChar c)
  | .comment v => .done (b.misc (.comment v))
  | .instruction n d => .done (b.misc (.instruction n d))
  | .doctype _ => .done b.err
  | .start n a flag => .done (b.bodyStart n a flag)
  | .stop n => .done (b.bodyEnd n)
  | .eof => if b.templates.isEmpty then .done b.checkEnd else b.templateEOF

end Builder
end Html.Parser
