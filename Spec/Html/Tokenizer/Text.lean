import Html.Tokenizer.Markup
import Html.Tokenizer.Tag

/-! HTML §§13.2.5.1–31. A raw-text end tag is appropriate only when
its name matches that of the last emitted start tag. -/
namespace Html.Tokenizer

def ordinary (s : State) (m : TextMode) (c : Char) : State :=
  let t := s.go (.text m)
  if c = '\x00' then (t.err "unexpected-null-character").put (if m == .data then c else '�')
  else t.put c

private def escaped (s : State) (double : Bool) (dashes : Nat) (c : Char) : State :=
  let normal := if double then TextMode.doubleEscaped else TextMode.escaped
  if c = '-' then
    let m := if double then (if dashes == 0 then TextMode.doubleDash else .doubleDashDash)
             else (if dashes == 0 then TextMode.escapedDash else .escapedDashDash)
    (s.put c).go (.text m)
  else if c = '<' then
    if double then (s.put c).go (.text .doubleLess) else s.go (.less .escaped)
  else if c = '>' ∧ dashes = 2 then (s.put c).go (.text .script)
  else ordinary s normal c

private def doubleBoundary (s : State) (ending : Bool) (c : Char) : State :=
  if space c || c == '/' || c == '>' then
    let double := (s.buf == "script") != ending
    (s.put c).go (.text (if double then .doubleEscaped else .escaped))
  else if c.isAlpha then ((s.put c).push (lower c)).go (.text (if ending then .doubleEnd else .doubleStart))
  else escaped s ending 0 c

def baseText (read : Reader) (s : State) (m : TextMode) (c : Char) (cs : List Char) : Move :=
  if c = '<' ∧ m ≠ .plaintext then one (s.go (.less m))
  else if c = '&' ∧ (m = .data ∨ m = .rcdata) then reference read (s.go (.text m)) false cs
  else one (ordinary s m c)

def textStep (read : Reader) (s : State) (m : TextMode) (c : Char) (cs : List Char) : Move :=
  match m with
  | .escapeStart | .escapeStartDash =>
    if c = '-' then one ((s.put c).go (.text (if m == .escapeStart then .escapeStartDash else .escapedDashDash)))
    else baseText read s .script c cs
  | .escaped => one (escaped s false 0 c)
  | .escapedDash => one (escaped s false 1 c)
  | .escapedDashDash => one (escaped s false 2 c)
  | .doubleEscaped => one (escaped s true 0 c)
  | .doubleDash => one (escaped s true 1 c)
  | .doubleDashDash => one (escaped s true 2 c)
  | .doubleLess =>
    if c = '/' then one (((s.put c).setBuf "").go (.text .doubleEnd))
    else one (escaped s true 0 c)
  | .doubleStart => one (doubleBoundary s false c)
  | .doubleEnd => one (doubleBoundary s true c)
  | _ => baseText read s m c cs

private def beginTag (s : State) (closing : Bool) (c : Char) : State :=
  {s with mode := .tag .name, tag := {closing, name := String.singleton (lower c)}}

def lessStep (read : Reader) (s : State) (m : TextMode) (c : Char) (cs : List Char) : Move :=
  if c = '/' then one ((s.setBuf "").go (.endOpen m))
  else match m with
  | .data =>
    if c = '!' then one (s.go .markup)
    else if c = '?' then one ((s.setBuf "").go .piOpen)
    else if c.isAlpha then one (beginTag s false c)
    else textStep read ((s.err "invalid-first-character-of-tag-name").put '<') .data c cs
  | .script =>
    if c = '!' then one ((s.write ['<', '!']).go (.text .escapeStart))
    else textStep read (s.put '<') m c cs
  | .escaped =>
    if c.isAlpha then one (doubleBoundary ((s.put '<').setBuf "") false c)
    else one (escaped (s.put '<') false 0 c)
  | _ => textStep read (s.put '<') m c cs

def endName (read : Reader) (s : State) (m : TextMode) (c : Char) (cs : List Char) : Move :=
  if c.isAlpha then one ((s.push c).go (.endName m))
  else if (space c || c == '/' || c == '>') && !s.buf.isEmpty && s.lastStart == some (asciiKey s.buf) then
    one (beforeAttr {s with tag := {closing := true, name := asciiKey s.buf}} c)
  else textStep read (s.write (['<', '/'] ++ s.buf.toList)) m c cs

def endOpen (read : Reader) (s : State) (m : TextMode) (c : Char) (cs : List Char) : Move :=
  if m ≠ .data then endName read s m c cs
  else if c.isAlpha then one (beginTag s true c)
  else if c = '>' then one ((s.err "missing-end-tag-name").go (.text .data))
  else one (bogusComment ((s.err "invalid-first-character-of-tag-name").setBuf "") c)

end Html.Tokenizer
