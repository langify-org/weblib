import Html.Tokenizer.Basic

/-! HTML §§13.2.5.8 and 13.2.5.32–40. -/
namespace Html.Tokenizer

def startName (s : State) (c : Char) : State :=
  let t := { s with tag := { s.tag with current := ⟨"", ""⟩, discard := false } }
  if c = '=' then (t.err "unexpected-equals-sign-before-attribute-name").attrChar c
  else t.attrChar c

def beforeAttr (s : State) (c : Char) : State :=
  if space c then s.go (.tag .beforeAttr)
  else if c = '/' then s.go (.tag .slash)
  else if c = '>' then s.finishTag
  else startName s c

def afterName (s : State) (c : Char) : State :=
  if space c then s.go (.tag .afterName)
  else if c = '=' then s.go (.tag .beforeValue)
  else beforeAttr s.finishAttr c

def valueStep (read : Reader) (s : State) (quote : Option Char) (c : Char) (cs : List Char) : Move :=
  if c = '&' then reference read s true cs
  else if c = '\x00' then one ((s.err "unexpected-null-character").value "�")
  else match quote with
  | some q =>
    if c = q then one (s.finishAttr.go (.tag .afterQuoted)) else one (s.value (String.singleton c))
  | none =>
    if space c then one (s.finishAttr.go (.tag .beforeAttr))
    else if c = '>' then one s.finishAttr.finishTag
    else
      let t := if c ∈ ['"', '\'', '<', '=', '`'] then
          s.err "unexpected-character-in-unquoted-attribute-value"
        else s
      one (t.value (String.singleton c))

def tagStep (read : Reader) (s : State) (m : TagMode) (c : Char) (cs : List Char) : Move :=
  match m with
  | .name =>
    if space c || c == '/' || c == '>' then one (beforeAttr s c)
    else
      let t := if c = '\x00' then s.err "unexpected-null-character" else s
      one { t with tag := { t.tag with name := t.tag.name.push (tokenChar c) } }
  | .beforeAttr => one (beforeAttr s c)
  | .attrName =>
    if decide (NameState.Reconsume c) || c == '=' then one (afterName s.finishName c)
    else one (s.attrChar c)
  | .afterName => one (afterName s c)
  | .beforeValue =>
    if space c then one s
    else if c = '"' ∨ c = '\'' then one (s.go (.tag (.quoted c)))
    else if c = '>' then one (s.err "missing-attribute-value").finishAttr.finishTag
    else valueStep read (s.go (.tag .bare)) none c cs
  | .quoted q => valueStep read s (some q) c cs
  | .bare => valueStep read s none c cs
  | .afterQuoted =>
    let t := if space c || c == '/' || c == '>' then s
      else s.err "missing-whitespace-between-attributes"
    one (beforeAttr t c)
  | .slash =>
    if c = '>' then one (s.finishTag true)
    else one (beforeAttr (s.err "unexpected-solidus-in-tag") c)

/-- Once a duplicate name has been recognized, consuming its value cannot
replace the retained value. -/
theorem discard_value (s : State) (dup : s.tag.current.name ∈ s.tag.attrs.map Attribute.name)
    (v : String) : (s.finishName.value v).finishAttr.tag.attrs = s.tag.attrs := by
  simp [State.finishName, dup, State.value, State.finishAttr, State.err]

end Html.Tokenizer
