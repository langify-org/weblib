import Lean.Data.Markdown
import Markup

/-! Check bilingual pairs, local destinations and anchors using the toolchain's
CommonMark parser. HTML attributes and GitHub line links need separate checks. -/
open Lean.Markdown System
namespace Docs

structure Page where
  anchors : Std.HashSet String := ∅
  headings : Std.HashMap String Nat := ∅
  links : Array String := #[]
  deriving Inhabited

private def Page.link (p : Page) (dest : String) : Page :=
  if dest.isEmpty then p else {p with links := p.links.push dest}

private def Page.html (p : Page) (html : String) : Page :=
  Markup.fold html p fun p event => Id.run do
    let .start _ attrs := event | return p
    let mut page := p
    for (key, value) in attrs do
      match key with
      | "name" | "id" => page := {page with anchors := page.anchors.insert value}
      | "href" | "src" => page := page.link value
      | "srcset" =>
        for entry in value.splitOn "," do
          page := page.link (entry.trimAscii.takeWhile (!Char.isWhitespace ·)).copy
      | _ => pure ()
    return page

private def slug (text : String) : String :=
  text.trimAscii.foldl (init := "") fun acc c =>
    if c == ' ' || c == '\t' then acc.push '-'
    else if c == '-' || c == '_' then acc.push c
    else if isAsciiControl c || isUnicodePunctuation c || isUnicodeWhitespace c then acc
    else pushCaseFolded acc c

private def Page.heading (p : Page) (text : String) : Page := Id.run do
  let base := slug text
  if base.isEmpty then return p
  let mut n := p.headings.getD base 0
  let mut id := base
  while p.headings.contains id do
    n := n + 1
    id := s!"{base}-{n}"
  return {p with anchors := p.anchors.insert id, headings := (p.headings.insert base n).insert id 0}

private partial def inlines (xs : Array (Inline s)) : StateM Page String := do
  let mut text := ""
  for x in xs do
    match x with
    | .text t | .escape _ t => text := text ++ t.copy
    | .entity _ t => text := text ++ t
    | .code _ t _ => text := text ++ t.text
    | .bold _ children _ | .italic _ children _ => text := text ++ (← inlines children)
    | .link _ children _ target | .image _ _ children _ target =>
      if target matches .inline .. then modify (·.link target.destination)
      text := text ++ (← inlines children)
    | .html lines => modify (·.html lines.text)
    | .autolink _ url _ _ => text := text ++ url.copy
    | _ => text := text.push ' '
  return text

private partial def blocks (xs : Array (Block s)) : StateM Page Unit := do
  for x in xs do
    match x with
    | .atxHeading _ _ content _ | .setextHeading _ content _ =>
      let title ← inlines content
      modify (·.heading title)
    | .paragraph content =>
      discard <| inlines content
      -- Also check standalone reference definitions adjacent to other text.
      for line in ((Inline.extentOf? content).map (·.copy) |>.getD "").lines do
        if line.trimAsciiStart.startsWith "[" && line.contains "]:" then
          let refs := parseDocument line
          if let some (Block.linkRefDef ref) := refs[0]? then
            modify (·.link ref.destination.text)
    | .linkRefDef ref => modify (·.link ref.destination.text)
    | .html lines => modify (·.html ("\n".intercalate (lines.toList.map (·.source.copy))))
    | .blockquote _ children | .listItem _ children | .list _ _ children => blocks children
    | _ => pure ()

def parse (text : String) : Page := (blocks (parseDocument text.toSlice)).run {} |>.2

private def hex? (c : UInt8) : Option UInt8 :=
  if 48 ≤ c && c ≤ 57 then some (c - 48)
  else if 65 ≤ c && c ≤ 70 then some (c - 55)
  else if 97 ≤ c && c ≤ 102 then some (c - 87)
  else none

private def unquote (s : String) : String := Id.run do
  if !s.contains '%' then return s
  let bytes := s.toUTF8
  let mut out := ByteArray.empty
  let mut i := 0
  while i < bytes.size do
    if bytes[i]! == 37 && i + 2 < bytes.size then
      if let (some a, some b) := (hex? bytes[i+1]!, hex? bytes[i+2]!) then
        out := out.push (a * 16 + b)
        i := i + 3
        continue
    out := out.push bytes[i]!
    i := i + 1
  return (String.fromUTF8? out).getD s

private def lineRange (s : String) : Option (Nat × Nat) := do
  let body ← s.dropPrefix? "L"
  match body.copy.splitOn "-L" with
  | [n] => let i ← n.toNat?; return (i, i)
  | [a, b] => return (← a.toNat?, ← b.toNat?)
  | _ => none

private def exempt (path : String) : Bool :=
  path == "AGENTS.md" || path == "THIRD_PARTY_NOTICES.md" ||
    path.startsWith "docs/progress/" || path.startsWith ".github/"

abbrev Pages := Std.TreeMap String Page

private def pairError (pages : Pages) (file : String) : Option String := do
  if let some stem := file.dropSuffix? ".ja.md" then
    let en := stem.copy ++ ".md"
    if exempt en then return s!"unexpected .ja.md for single-language file {en}"
    if !pages.contains en then return s!"orphan Japanese translation without canonical {en}"
  else if !exempt file then
    let ja := (file.dropEnd 3).copy ++ ".ja.md"
    if !pages.contains ja then return s!"missing mandatory Japanese translation {ja}"
  none

private def linkError (root : FilePath) (pages : Pages) (file raw : String) : IO (Option String) := do
  if ["http://", "https://", "mailto:"].any (raw.startsWith ·) then return none
  if raw.contains "://" then return some s!"unsupported URI scheme in link '{raw}'"
  let parts := raw.splitOn "#"
  let path := unquote (((parts.headD "").splitOn "?").headD "")
  let frag := unquote ("#".intercalate parts.tail!)
  let source := root / file
  let dest := if path.isEmpty then source else source.parent.getD root / path
  -- Resolve the longest existing ancestor to catch missing paths outside the tree too.
  let mut existing := dest
  while !(← existing.pathExists) do
    let some parent := existing.parent | break
    if parent == existing then break
    existing := parent
  let target ← IO.FS.realPath existing
  unless root.components.isPrefixOf target.components && !path.contains '\x00' do
    return some s!"link '{raw}' escapes repository root"
  if existing != dest then return some s!"broken relative link '{raw}'"
  if frag.isEmpty then return none
  let rel := (target.toString.dropPrefix (root.toString ++ "/")).copy
  if ← target.isDir then
    let readme := if target == root then "README.md" else rel ++ "/README.md"
    unless (pages.getD readme {}).anchors.contains frag do
      return some s!"fragment '#{frag}' on directory link '{raw}'"
  else if target.extension == some "md" then
    unless (pages.getD rel {}).anchors.contains frag do
      return some s!"missing heading/anchor '#{frag}' in {rel}"
  else
    let some (start, stop) := lineRange frag
      | return some s!"unsupported fragment '#{frag}' on non-Markdown file '{raw}'"
    let n := (← IO.FS.readFile target).lines.length
    unless 1 ≤ start && start ≤ stop && stop ≤ n do
      return some s!"out-of-range line anchor '#{frag}' ({n} lines) in '{raw}'"
  return none

def check (dir : FilePath) : IO (Nat × Array String) := do
  let root ← IO.FS.realPath dir
  let mut pages : Pages := ∅
  let mut errors := #[]
  let files ← root.walkDir fun path => do
    if [".git", ".lake", "__pycache__"].contains (path.fileName.getD "") then return false
    return (← path.symlinkMetadata).type == .dir
  for path in files do
    unless path.extension == some "md" do continue
    unless (← path.symlinkMetadata).type == .file do continue
    let rel := (path.toString.dropPrefix (root.toString ++ "/")).copy
    let text ← IO.FS.readFile path
    if text.trimAscii.isEmpty then errors := errors.push s!"{rel}: empty Markdown file"
    pages := pages.insert rel (parse text)
  if pages.isEmpty then errors := errors.push "no Markdown files found"
  for (file, page) in pages do
    if let some err := pairError pages file then errors := errors.push s!"{file}: {err}"
    for link in page.links do
      if let some err ← linkError root pages file link then errors := errors.push s!"{file}: {err}"
  return (pages.size, errors)

end Docs

def main (args : List String) : IO UInt32 := do
  let (n, errors) ← Docs.check (args.headD ".")
  if !errors.isEmpty then
    errors.forM IO.eprintln
    IO.eprintln s!"Documentation check failed with {errors.size} error(s)"
    return 1
  IO.println s!"Checked {n} Markdown files: bilingual pairs and relative links OK"
  return 0
