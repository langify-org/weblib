import Html.Tokenizer.Basic

/-! HTML §§13.2.5.53–68. Public and system identifiers distinguish missing
from present but empty. -/
namespace Html.Tokenizer

def State.quirk (s : State) (code : String) :=
  { s.err code with doc := {s.doc with quirks := true} }

def State.sendDoc (s : State) := s.outlined (.doctype s.doc)

private def bogus (s : State) (c : Char) : State :=
  if c = '>' then s.sendDoc
  else if c = '\x00' then (s.err "unexpected-null-character").go (.doc .bogus)
  else s.go (.doc .bogus)

private def pushName (s : State) (c : Char) : State :=
  let t := if c = '\x00' then s.err "unexpected-null-character" else s
  { t with mode := .doc .name, doc := { t.doc with
    name := some ((t.doc.name.getD "").push (tokenChar c)) } }

private def idKind (pub : Bool) := if pub then "public" else "system"

private def setId (s : State) (pub : Bool) (v : String) : State :=
  let d := if pub then {s.doc with publicId := some v} else {s.doc with systemId := some v}
  { s with doc := d }

private def beforeId (s : State) (pub keyword : Bool) (c : Char) : State :=
  if space c then s.go (.doc (.beforeId pub))
  else if c = '"' ∨ c = '\'' then
    let t := if keyword then s.err s!"missing-whitespace-after-doctype-{idKind pub}-keyword" else s
    (setId t pub "").go (.doc (.quoted pub c))
  else if c = '>' then (s.quirk s!"missing-doctype-{idKind pub}-identifier").sendDoc
  else bogus (s.quirk s!"missing-quote-before-doctype-{idKind pub}-identifier") c

def docStep (s : State) (m : DocMode) (c : Char) (cs : List Char) : Move :=
  match m with
  | .start | .beforeName =>
    if space c then one (s.go (.doc .beforeName))
    else if c = '>' then one (s.quirk "missing-doctype-name").sendDoc
    else
      let t := if m == .start then s.err "missing-whitespace-before-doctype-name" else s
      one (pushName t c)
  | .name =>
    if space c then one (s.go (.doc .afterName))
    else if c = '>' then one s.sendDoc
    else one (pushName s c)
  | .afterName =>
    if space c then one s
    else if c = '>' then one s.sendDoc
    else
      let key := ((c :: cs).take 6).map lower
      if key == "public".toList then ⟨s.go (.doc (.keyword true)), 5⟩
      else if key == "system".toList then ⟨s.go (.doc (.keyword false)), 5⟩
      else one (bogus (s.quirk "invalid-character-sequence-after-doctype-name") c)
  | .keyword pub => one (beforeId s pub true c)
  | .beforeId pub => one (beforeId s pub false c)
  | .quoted pub q =>
    if c = q then one (s.go (.doc (if pub then .afterPublic else .afterSystem)))
    else if c = '>' then one (s.quirk s!"abrupt-doctype-{idKind pub}-identifier").sendDoc
    else
      let v := (if pub then s.doc.publicId else s.doc.systemId).getD ""
      let t := if c = '\x00' then s.err "unexpected-null-character" else s
      one (setId t pub (v.push (if c = '\x00' then '�' else c)))
  | .afterPublic | .betweenIds =>
    if space c then one (s.go (.doc .betweenIds))
    else if c = '>' then one s.sendDoc
    else if c = '"' ∨ c = '\'' then
      let t := if m == .afterPublic then
        s.err "missing-whitespace-between-doctype-public-and-system-identifiers" else s
      one (beforeId t false false c)
    else one (bogus (s.quirk "missing-quote-before-doctype-system-identifier") c)
  | .afterSystem =>
    if space c then one s
    else if c = '>' then one s.sendDoc
    else one (bogus (s.err "unexpected-character-after-doctype-system-identifier") c)
  | .bogus => one (bogus s c)

end Html.Tokenizer
