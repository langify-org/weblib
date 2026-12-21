import Html.Parser.Body

/-! HTML §§13.2.6.4.9–15. Pending table text is buffered until the
first non-character token. Implicit table elements are inserted directly
where the specification immediately reprocesses a start tag. -/
namespace Html.Parser.Builder
open Tokenizer (Token)

def fosterToken (b : Builder) (t : Token) : Action :=
  match {b.err "foster parenting" with foster := true}.bodyStep t with
  | .done s => .done {s with foster := false}
  | .retry s => .retry {s with foster := false}

def flushTable (b : Builder) : Builder :=
  let cs := b.pending.reverse
  let t := if cs.all Syntax.whitespace then cs.foldl write b
    else cs.foldl bodyChar {b.err "non-space table text" with foster := true}
  {t with mode := b.original.stable, foster := false, pending := []}

def tableTextStep (b : Builder) : Token → Action
  | .char '\x00' => .done b.err
  | .char c => .done {b with pending := c :: b.pending}
  | _ => .retry b.flushTable

def startCell (b : Builder) (name : String) (a : List Attribute) : Builder :=
  let t := b.untilName ["tr", "template", "html"]
  (t.insert name a).mark.go .cell

def startRow (b : Builder) (name : String) (a : List Attribute) : Builder :=
  let t := b.untilName ["tbody", "thead", "tfoot", "template", "html"]
  if name == "tr" then (t.insert "tr" a).go .row
  else (t.err.insert "tr").startCell name a

def tableStep (b : Builder) (t : Token) : Action :=
  match t with
  | .char _ =>
    if b.current.among ["table", "tbody", "template", "tfoot", "thead", "tr"] then
      let s := {b with pending := [], original := b.mode, mode := .tableText}
      s.tableTextStep t
    else b.fosterToken t
  | .comment v => .done (b.misc (.comment v))
  | .instruction n d => .done (b.misc (.instruction n d))
  | .doctype _ => .done b.err
  | .start "table" .. =>
    if b.inScope "table" .table then .retry (b.err.close "table").reset else .done b.err
  | .start "input" a _ =>
    if hidden a then .done (b.err.void "input" a) else b.fosterToken t
  | .start "form" a _ =>
    if b.form.isSome && !b.templateContents then .done b.err
    else
      let s := b.err.insert "form" a
      .done (if b.templateContents then s.pop else {s.pop with form := some s.top})
  | .start n a _ =>
    if n ∈ ["style", "script", "template"] then b.headStep t
    else if tableParts.contains n then
      let s := b.untilName ["table", "template", "html"]
      .done (match n with
        | "caption" => (s.mark.insert n a).go .caption
        | "colgroup" => (s.insert n a).go .colgroup
        | "col" => ((s.insert "colgroup").void n a).go .colgroup
        | "tbody" | "tfoot" | "thead" => (s.insert n a).go .tableBody
        | _ => (s.insert "tbody").startRow n a)
    else b.fosterToken t
  | .stop "table" =>
    if b.inScope "table" .table then .done (b.close "table").reset else .done b.err
  | .stop "template" => b.headStep t
  | .stop n =>
    if n ∈ ["body", "html"] || tableParts.contains n then .done b.err else b.fosterToken t
  | .eof => b.bodyStep t

def finishCaption (b : Builder) (again : Bool) : Action :=
  if !b.inScope "caption" .table then .done b.err
  else
    let s := (b.endScoped "caption" .table).clear.go .inTable
    if again then .retry s else .done s

def captionStep (b : Builder) (t : Token) : Action :=
  match t with
  | .stop "caption" => b.finishCaption false
  | .stop "table" => b.finishCaption true
  | .start n .. => if tableParts.contains n then b.finishCaption true else b.bodyStep t
  | .stop n => if n ∈ ["body", "html"] || tableParts.contains n then .done b.err else b.bodyStep t
  | _ => b.bodyStep t

def colgroupStep (b : Builder) (t : Token) : Action :=
  let next := if b.current.is "colgroup" then Action.retry (b.pop.go .inTable) else .done b.err
  match t with
  | .char c => if Syntax.whitespace c then .done (b.write c) else next
  | .comment _ | .instruction .. | .doctype _ | .start "html" .. | .eof => b.bodyStep t
  | .start "col" a _ => .done (b.void "col" a)
  | .stop "colgroup" =>
    if b.current.is "colgroup" then .done (b.pop.go .inTable) else .done b.err
  | .stop "col" => .done b.err
  | .start "template" .. | .stop "template" => b.headStep t
  | _ => next

def groups := ["tbody", "tfoot", "thead"]

def finishGroup (b : Builder) (name : Option String) : Action :=
  if !b.sees (fun i => (b.el i).among (name.elim groups (fun n => [n]))) .table then .done b.err
  else
    let t := (b.untilName (groups ++ ["template", "html"])).pop.go .inTable
    if name.isSome then .done t else .retry t

def tableBodyStep (b : Builder) (t : Token) : Action :=
  match t with
  | .start n a _ =>
    if n ∈ ["tr", "th", "td"] then .done (b.startRow n a)
    else if tableParts.contains n then b.finishGroup none else b.tableStep t
  | .stop "table" => b.finishGroup none
  | .stop n =>
    if groups.contains n then b.finishGroup (some n)
    else if tableParts.contains n || n ∈ ["body", "html"] then .done b.err else b.tableStep t
  | _ => b.tableStep t

def finishRow (b : Builder) (again : Bool) : Action :=
  if !b.inScope "tr" .table then .done b.err
  else
    let t := (b.untilName ["tr", "template", "html"]).pop.go .tableBody
    if again then .retry t else .done t

def rowStep (b : Builder) (t : Token) : Action :=
  match t with
  | .start n a _ =>
    if n ∈ ["th", "td"] then .done (b.startCell n a)
    else if tableParts.contains n then b.finishRow true else b.tableStep t
  | .stop "tr" => b.finishRow false
  | .stop "table" => b.finishRow true
  | .stop n =>
    if groups.contains n then
      if !b.inScope n .table then .done b.err
      else if !b.inScope "tr" .table then .done b else b.finishRow true
    else if tableParts.contains n || n ∈ ["body", "html"] then .done b.err else b.tableStep t
  | _ => b.tableStep t

def finishCell (b : Builder) (name : Option String) : Action :=
  let names := name.elim ["td", "th"] (fun n => [n])
  if !b.sees (fun i => (b.el i).among names) .table then .done b.err
  else
    let s := b.implied
    let s := if s.current.among names then s else s.err
    let t := (s.untilName names).pop.clear.go .row
    if name.isSome then .done t else .retry t

def cellStep (b : Builder) (t : Token) : Action :=
  match t with
  | .start n .. => if tableParts.contains n then b.finishCell none else b.bodyStep t
  | .stop n =>
    if n ∈ ["td", "th"] then b.finishCell (some n)
    else if n ∈ ["body", "caption", "col", "colgroup", "html"] then .done b.err
    else if n ∈ ["table", "tr"] || groups.contains n then
      if b.inScope n .table then b.finishCell none else .done b.err
    else b.bodyStep t
  | _ => b.bodyStep t

end Html.Parser.Builder
