import Lean.Data.Markdown.Text

/-! Small streaming reader for attributes and text in repository documents and
pinned HTML editions. No DOM construction, resource loading or script execution. -/
namespace Markup

abbrev Attributes := List (String × String)

inductive Event where
  | start (tag : String) (attrs : Attributes)
  | stop (tag : String)
  | text (value : String.Slice)

/-- Decode character references, keeping backslashes literal in HTML. -/
def decode (s : String) : String :=
  if s.contains '&' then Lean.Markdown.decodeText (s.replace "\\" "\\\\") else s

private def splitAtMarker (s : String.Slice) (stop : String) : String.Slice × String.Slice :=
  match s.find? stop with
  | none => (s, "".toSlice)
  | some p => (s.sliceTo p, (s.sliceFrom p).dropPrefix stop)

private def readAttrs (input : String.Slice) : Attributes × String.Slice := Id.run do
  let mut s := input.trimAsciiStart
  let mut attrs := []
  while !s.isEmpty && s.front != '>' do
    let name := s.takeWhile (fun (c : Char) => !c.isWhitespace && !"=/>".contains c)
    if name.isEmpty then
      s := (s.drop 1).trimAsciiStart
      continue
    s := (s.dropPrefix name).trimAsciiStart
    unless s.startsWith "=" do continue
    s := (s.drop 1).trimAsciiStart
    let (value, rest) := if !s.isEmpty && (s.front == '"' || s.front == '\'') then
        splitAtMarker (s.drop 1) (String.singleton s.front)
      else
        let v := s.takeWhile (fun (c : Char) => !c.isWhitespace && c != '>')
        (v, s.dropPrefix v)
    attrs := (name.copy.toLower, decode value.copy) :: attrs
    s := rest.trimAsciiStart
  return (attrs.reverse, s.drop 1)

def fold (input : String) (init : α) (step : α → Event → α) : α := Id.run do
  let mut s := input.toSlice
  let mut state := init
  while !s.isEmpty do
    if s.front != '<' then
      let t := s.takeWhile (· != '<')
      state := step state (.text t)
      s := s.dropPrefix t
      continue
    s := s.drop 1
    if s.startsWith "!--" then
      s := (splitAtMarker (s.drop 3) "-->").2
    else if s.startsWith "!" || s.startsWith "?" then
      s := (splitAtMarker s ">").2
    else
      let closing := s.startsWith "/"
      if closing then s := s.drop 1
      if s.isEmpty || !s.front.isAlpha then
        state := step state (.text "<".toSlice)
        continue
      let tag := (s.takeWhile (fun (c : Char) => c.isAlphanum || "-:".contains c)).copy.toLower
      s := s.drop tag.length
      if closing then
        state := step state (.stop tag)
        s := (splitAtMarker s ">").2
      else
        let (attrs, rest) := readAttrs s
        state := step state (.start tag attrs)
        s := rest
        if tag == "script" || tag == "style" then
          s := (splitAtMarker s s!"</{tag}>").2
          state := step state (.stop tag)
  return state

end Markup
