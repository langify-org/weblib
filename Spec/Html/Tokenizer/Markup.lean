import Html.Tokenizer.Basic

/-! HTML §§13.2.5.41–52 and 69–76. -/
namespace Html.Tokenizer

def State.sendComment (s : State) := s.outlined (.comment s.buf)

def bogusComment (s : State) (c : Char) : State :=
  if c = '>' then s.sendComment
  else if c = '\x00' then ((s.err "unexpected-null-character").push '�').go (.comment .bogus)
  else (s.push c).go (.comment .bogus)

private def body (s : State) (c : Char) : State :=
  match c with
  | '<' => (s.push c).go (.comment .lt)
  | '-' => s.go (.comment .endDash)
  | '\x00' => ((s.err "unexpected-null-character").push '�').go (.comment .body)
  | _ => (s.push c).go (.comment .body)

private def closing (s : State) (c : Char) : State :=
  match c with
  | '>' => s.sendComment
  | '!' => s.go (.comment .endBang)
  | '-' => (s.push '-').go (.comment .closing)
  | _ => body (s.add "--") c

def commentStep (s : State) (m : CommentMode) (c : Char) : State :=
  match m with
  | .bogus => bogusComment s c
  | .start | .startDash =>
    if c = '-' then s.go (.comment (if m == .start then .startDash else .closing))
    else if c = '>' then (s.err "abrupt-closing-of-empty-comment").sendComment
    else body (if m == .start then s else s.push '-') c
  | .body => body s c
  | .lt => if c = '!' then (s.push c).go (.comment .bang) else body s c
  | .bang => if c = '-' then s.go (.comment .bangDash) else body s c
  | .bangDash => if c = '-' then s.go (.comment .bangDashDash) else body (s.push '-') c
  | .bangDashDash => closing (if c = '>' then s else s.err "nested-comment") c
  | .endDash => if c = '-' then s.go (.comment .closing) else body (s.push '-') c
  | .closing => closing s c
  | .endBang =>
    if c = '-' then (s.add "--!").go (.comment .endDash)
    else if c = '>' then (s.err "incorrectly-closed-comment").sendComment
    else body (s.add "--!") c

def markup (s : State) (c : Char) (cs : List Char) : Move :=
  let xs := (c :: cs).take 7
  if "--".toList.isPrefixOf xs then ⟨(s.setBuf "").go (.comment .start), 1⟩
  else if xs.map lower == "doctype".toList then ⟨{ s with doc := {}, mode := .doc .start }, 6⟩
  else if xs == "[CDATA[".toList then
    if s.foreignContent then ⟨s.go .cdata, 6⟩
    else ⟨(({ s with pos := s.pos + 6 : State }.err "cdata-in-html-content").setBuf "[CDATA[").go (.comment .bogus), 6⟩
  else one (bogusComment ((s.err "incorrectly-opened-comment").setBuf "") c)

def cdata (s : State) (c : Char) : State :=
  if c = ']' then s.go .bracket else (s.put c).go .cdata

def instructionData (s : State) (c : Char) : State :=
  if c = '?' then s.go .piQuestion
  else if c = '>' then s.outlined (.instruction s.target s.buf)
  else (s.push c).go .piData

def instructionAfter (s : State) (c : Char) : State :=
  if space c then s.go .piAfter else instructionData s c

def invalidTarget (s : State) (code : String) (c : Char) : State :=
  bogusComment ((s.err code).setBuf ("?" ++ s.buf)) c

def instructionTarget (s : State) (c : Char) : State :=
  if space c || c == '?' || c == '>' then
    if asciiKey s.buf ∈ ["xml", "xml-stylesheet"] then
      invalidTarget s "disallowed-processing-instruction-target" c
    else instructionAfter { s with target := s.buf, buf := "" } c
  else if c.isAlphanum || c == '-' || c == '_' then (s.push c).go .piTarget
  else invalidTarget s "invalid-processing-instruction-target" c

end Html.Tokenizer
