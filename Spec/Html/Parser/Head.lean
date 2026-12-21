import Html.Parser.Stack

/-! HTML §§13.2.6.2 and 13.2.6.4.1–6,8.
A request changes how the next scalar is read. A retry concerns only
the current token and must happen before returning to the tokenizer. -/
namespace Html.Parser
open Tokenizer (Token TextMode)

inductive Action where
  | done (builder : Builder)
  | retry (builder : Builder)
  deriving Repr

def metadataNames := ["base", "basefont", "bgsound", "link", "meta", "noframes",
    "script", "style", "template", "title"]

namespace Builder

def beginText (b : Builder) (name : String) (attrs : List Attribute) (m : TextMode) : Builder :=
  {b.insert name attrs with original := b.mode, mode := .text, request := some m}

def endText (b : Builder) : Builder := b.pop.go b.original.stable

theorem text_restore (b : Builder) (n : String) (a : List Attribute) (m : TextMode) :
    let t := b.beginText n a m
    t.request = some m ∧ t.mode = .text ∧ t.endText.mode = b.mode.stable ∧ t.endText.stack = b.stack := by
  exact ⟨rfl, rfl, rfl, rfl⟩

def textStep (b : Builder) : Token → Action
  | .char c => .done (b.write c)
  | .eof => .retry (b.err "unclosed text").endText
  | .stop _ => .done b.endText
  | _ => .done (b.err "unexpected token in text")

def void (b : Builder) (name : String) (a : List Attribute) : Builder :=
  {(b.insert name a).pop with acknowledged := true}

def startHtml (b : Builder) (a : List Attribute) : Builder :=
  if b.has "template" then b.err
  else b.err.mergeAttrs (b.stack.getLast?.getD 0) a

def startMeta (b : Builder) (name : String) (a : List Attribute) : Builder :=
  match name with
  | "title" => b.beginText name a .rcdata
  | "style" | "noframes" => b.beginText name a .rawtext
  | "script" => b.beginText name a .script
  | "template" =>
    {(b.insert name a).mark.noFrames with mode := .inTemplate, templates := .inTemplate :: b.templates}
  | _ => b.void name a

def endTemplate (b : Builder) := if b.has "template" then b.closeTemplate else b.err

def leadingStep (b : Builder) (t : Token) : Action :=
  match Tree.initialStep b.cfg.settings b.leading t with
  | .consume l =>
    let b := {b with acknowledged := true}
    if l.stage == .inHead then .done (b.beginHead l) else .done {b with leading := l}
  | .reprocess l => .retry (b.beginHead l)

def headStep (b : Builder) (t : Token) : Action :=
  let next := Action.retry (b.pop.go .afterHead)
  match t with
  | .char c => if Syntax.whitespace c then .done (b.write c) else next
  | .comment v => .done (b.misc (.comment v))
  | .instruction n d => .done (b.misc (.instruction n d))
  | .doctype _ => .done b.err
  | .start "html" a _ => .done (b.startHtml a)
  | .start "head" .. => .done b.err
  | .start "noscript" a _ =>
    if b.cfg.scripting then .done (b.beginText "noscript" a .rawtext)
    else .done ((b.insert "noscript" a).go .headNoscript)
  | .start n a _ => if metadataNames.contains n then .done (b.startMeta n a) else next
  | .stop "head" => .done (b.pop.go .afterHead)
  | .stop "template" => .done b.endTemplate
  | .stop n => if n ∈ ["body", "html", "br"] then next else .done b.err
  | .eof => next

def noscriptStep (b : Builder) (t : Token) : Action :=
  let next := Action.retry (b.err.pop.go .inHead)
  match t with
  | .doctype _ | .comment _ | .instruction .. => b.headStep t
  | .char c => if Syntax.whitespace c then b.headStep t else next
  | .start n .. =>
    if n ∈ ["html", "basefont", "bgsound", "link", "meta", "noframes", "style"] then b.headStep t
    else if n ∈ ["head", "noscript"] then .done b.err else next
  | .stop "noscript" => .done (b.pop.go .inHead)
  | .stop "br" | .eof => next
  | .stop _ => .done b.err

def afterHeadStep (b : Builder) (t : Token) : Action :=
  let next := fun _ : Unit => Action.retry {(b.insert "body") with mode := .inBody, framesetOK := true}
  match t with
  | .char c => if Syntax.whitespace c then .done (b.write c) else next ()
  | .comment v => .done (b.misc (.comment v))
  | .instruction n d => .done (b.misc (.instruction n d))
  | .doctype _ => .done b.err
  | .start "html" a _ => .done (b.startHtml a)
  | .start "body" a _ => .done ((b.insert "body" a).noFrames.go .inBody)
  | .start "frameset" a _ => .done ((b.insert "frameset" a).go .frameset)
  | .start "head" .. => .done b.err
  | .start n a _ =>
    if metadataNames.contains n then
      let i := b.head.getD 0
      let s := {b.err with stack := i :: b.stack}
      let t := s.startMeta n a
      .done {t with stack := t.stack.erase i}
    else next ()
  | .stop "template" => .done b.endTemplate
  | .stop n => if n ∈ ["body", "html", "br"] then next () else .done b.err
  | .eof => next ()

end Builder
end Html.Parser
