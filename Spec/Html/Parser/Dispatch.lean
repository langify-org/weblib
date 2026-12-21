import Html.Parser.Tables

/-! HTML §§13.2.6.4.16–21, 13.4 and the tree construction dispatcher.
Processing a token can require several insertion modes without reading
another scalar. The relation below records that whole sequence. -/
namespace Html.Parser
open Tokenizer (Token TextMode)

def fragmentText (scripting : Bool) (e : Element) : TextMode :=
  if e.ns != .html then .data
  else match e.name with
  | "title" | "textarea" => .rcdata
  | "style" | "xmp" | "iframe" | "noembed" | "noframes" => .rawtext
  | "noscript" => if scripting then .rawtext else .data
  | "script" => .script
  | "plaintext" => .plaintext
  | _ => .data

namespace Builder

def initial (cfg : Config) : Builder :=
  let b : Builder := {cfg, docMode := cfg.settings.initialMode}
  match cfg.context with
  | none => {b with leading := {mode := cfg.settings.initialMode}}
  | some e =>
    let b := b.insert "html"
    let b := {b with
      leading := {stage := .beforeHead, mode := cfg.settings.initialMode}
      templates := if e.is "template" then [.inTemplate] else []
      -- External forms are outside the open-element stack. Zero is the
      -- document index, which can never be an open element.
      form := if e.is "form" || cfg.formAncestor then some 0 else none}
    b.reset

def templateStep (b : Builder) (t : Token) : Action :=
  match t with
  | .start n .. =>
    if metadataNames.contains n then b.headStep t
    else
      let m := match n with
        | "caption" | "colgroup" | "tbody" | "tfoot" | "thead" => Mode.inTable
        | "col" => .colgroup
        | "tr" => .tableBody
        | "td" | "th" => .row
        | _ => .inBody
      .retry {b with templates := b.templates.modifyHead (fun _ => m), mode := m}
  | .stop "template" => b.headStep t
  | .stop _ => .done b.err
  | .eof => b.templateEOF
  | _ => b.bodyStep t

def afterBodyStep (b : Builder) (t : Token) : Action :=
  let parent := if b.mode == .afterBody then b.stack.getLast?.getD 0 else 0
  match t with
  | .char c => if Syntax.whitespace c then b.bodyStep t else .retry (b.err.go .inBody)
  | .comment v => .done (b.misc (.comment v) (some parent))
  | .instruction n d => .done (b.misc (.instruction n d) (some parent))
  | .start "html" .. | .doctype _ => b.bodyStep t
  | .stop "html" =>
    if b.mode != .afterBody then .retry (b.err.go .inBody)
    else if b.cfg.context.isSome then .done b.err else .done (b.go .afterAfterBody)
  | .eof => .done b
  | _ => .retry (b.err.go .inBody)

def framesetStep (b : Builder) (t : Token) : Action :=
  let before := b.mode == .frameset
  let after := b.mode == .afterAfterFrameset
  let parent := if after then some 0 else none
  match t with
  | .char c =>
    if !Syntax.whitespace c then .done b.err
    else if after then b.bodyStep t else .done (b.write c)
  | .comment v => .done (b.misc (.comment v) parent)
  | .instruction n d => .done (b.misc (.instruction n d) parent)
  | .start "html" .. => b.bodyStep t
  | .start "noframes" .. => b.headStep t
  | .start "frameset" a _ => .done (if before then b.insert "frameset" a else b.err)
  | .start "frame" a _ => .done (if before then b.void "frame" a else b.err)
  | .stop "frameset" =>
    if !before || b.current.is "html" then .done b.err
    else if b.cfg.context.isNone && !b.pop.current.is "frameset" then .done (b.pop.go .afterFrameset)
    else .done b.pop
  | .stop "html" => .done (if b.mode == .afterFrameset then b.go .afterAfterFrameset else b.err)
  | .eof => .done (if before && !b.current.is "html" then b.err else b)
  | _ => .done b.err

def htmlStep (b : Builder) (t : Token) : Action :=
  match b.mode with
  | .leading => b.leadingStep t
  | .inHead => b.headStep t
  | .headNoscript => b.noscriptStep t
  | .afterHead => b.afterHeadStep t
  | .inBody => b.bodyStep t
  | .text => b.textStep t
  | .inTable => b.tableStep t
  | .tableText => b.tableTextStep t
  | .caption => b.captionStep t
  | .colgroup => b.colgroupStep t
  | .tableBody => b.tableBodyStep t
  | .row => b.rowStep t
  | .cell => b.cellStep t
  | .inTemplate => b.templateStep t
  | .afterBody | .afterAfterBody => b.afterBodyStep t
  | .frameset | .afterFrameset | .afterAfterFrameset => b.framesetStep t

def dispatch (b : Builder) (t : Token) : Action :=
  match b.foreignStep t with
  | .inl s => s.htmlStep t
  | .inr s => .done s

def startToken (b : Builder) : Builder :=
  {b with acknowledged := false, skipLF := false, request := none}

def finishToken (b : Builder) (t : Token) : Builder :=
  match t with
  | .start _ _ true => if b.acknowledged then b else b.err "unacknowledged self-closing flag"
  | _ => b

end Builder

inductive Handles (t : Token) : Builder → Builder → Prop where
  | done : b.dispatch t = .done s → Handles t b (s.finishToken t)
  | retry : b.dispatch t = .retry s → Handles t s out → Handles t b out

theorem Handles.unique {t b x y} (h : Handles t b x) (g : Handles t b y) : x = y := by
  induction h generalizing y with
  | done eq => cases g <;> grind
  | retry eq _ ih => cases g <;> grind

def Accepts (b : Builder) (t : Token) (out : Builder) : Prop :=
  if b.skipLF && t == .char '\n' then out = b.startToken
  else Handles t b.startToken out

theorem Accepts.unique {b t x y} (h : Accepts b t x) (g : Accepts b t y) : x = y := by
  unfold Accepts at *
  split at h
  · simp_all
  · split at g
    · contradiction
    · exact Handles.unique h g

end Html.Parser
