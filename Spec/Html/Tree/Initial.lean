import Html.Tree.Identifiers
import Html.Tokenizer
import Html.Syntax.Attribute

/-! HTML §§13.2.6.4.1–3. A document prefix ending on entry to "in head".
Model a fresh document, no sanitizer or script mutations. The result
records nodes in insertion order and leaves reprocessed tokens pending.
This is a projection onto document mode, nodes and parse errors, without
DOM object identity, side effects or parser callbacks. -/
namespace Html.Tree
open Tokenizer

inductive DocumentMode where
  | standards | limitedQuirks | quirks
  deriving Repr, DecidableEq

structure Settings where
  srcdoc : Bool := false
  locked : Bool := false
  initialMode : DocumentMode := .standards
  deriving Repr

def Settings.choose (cfg : Settings) (m : DocumentMode) : DocumentMode :=
  if cfg.srcdoc || cfg.locked then cfg.initialMode else m

private def starts (s : String) (keys : List String) :=
  keys.any fun key => s.startsWith (asciiKey key)

def doctypeMode (cfg : Settings) (d : Doctype) : DocumentMode :=
  let pub := asciiKey (d.publicId.getD "")
  let sys := asciiKey (d.systemId.getD "")
  let html4 := starts pub Identifiers.html4
  cfg.choose <|
    if d.quirks || d.name != some "html" ||
       Identifiers.publicExact.any (fun i => pub == asciiKey i) ||
       Identifiers.systemExact.any (fun i => sys == asciiKey i) ||
       starts pub Identifiers.publicPrefixes || (sys.isEmpty && html4) then .quirks
    else if starts pub Identifiers.xhtml || (!sys.isEmpty && html4) then .limitedQuirks
    else cfg.initialMode

def doctypeError (d : Doctype) : Bool :=
  d.name != some "html" || d.publicId.isSome ||
    d.systemId.any (fun id => id != "about:legacy-compat")

theorem mode_fixed (cfg : Settings) (d : Doctype) (h : cfg.srcdoc ∨ cfg.locked) :
    doctypeMode cfg d = cfg.initialMode := by
  rcases h with h | h <;> simp [doctypeMode, Settings.choose, h]

theorem forced (cfg : Settings) (d : Doctype) (h : d.quirks)
    (a : cfg.srcdoc = false) (b : cfg.locked = false) : doctypeMode cfg d = .quirks := by
  simp [doctypeMode, Settings.choose, h, a, b]

theorem missing_empty_mode (cfg : Settings) (d : Doctype) :
    doctypeMode cfg {d with systemId := none} =
      doctypeMode cfg {d with systemId := some ""} := rfl

inductive Stage where
  | initial | beforeHtml | beforeHead | inHead
  deriving Repr, DecidableEq

inductive Node where
  | comment (data : String)
  | instruction (target data : String)
  | doctype (name publicId systemId : String)
  deriving Repr, DecidableEq

inductive Issue where
  | badDoctype | missingDoctype | extraDoctype | unexpectedEnd | extraHtml | unacknowledgedSlash
  deriving Repr, DecidableEq

structure Leading where
  stage : Stage := .initial
  mode : DocumentMode := .standards
  beforeRoot : List Node := []
  rootAttrs : List Attribute := []
  beforeHead : List Node := []
  headAttrs : List Attribute := []
  errors : List Issue := []
  deriving Repr, DecidableEq

namespace Leading

def error (s : Leading) (issue : Issue) := {s with errors := s.errors ++ [issue]}

def insert (s : Leading) (node : Node) :=
  if s.stage == .beforeHead then {s with beforeHead := s.beforeHead ++ [node]}
  else {s with beforeRoot := s.beforeRoot ++ [node]}

def slash (s : Leading) (flag : Bool) :=
  if flag then s.error .unacknowledgedSlash else s

def documentType (s : Leading) (cfg : Settings) (d : Doctype) :=
  if s.stage != .initial then s.error .extraDoctype
  else
    let s := if doctypeError d then s.error .badDoctype else s
    let n := Node.doctype (d.name.getD "") (d.publicId.getD "") (d.systemId.getD "")
    {s.insert n with stage := .beforeHtml, mode := doctypeMode cfg d}

def noDoctype (s : Leading) (cfg : Settings) :=
  let t := if cfg.srcdoc then s else s.error .missingDoctype
  {t with stage := .beforeHtml, mode := cfg.choose .quirks}

def html (s : Leading) (attrs : List Attribute) (flag : Bool) :=
  if s.stage == .beforeHead then
    -- "in body" html start-tag rule, with no template on the stack.
    let added := attrs.filter fun a => !(s.rootAttrs.any fun b => a.name == b.name)
    { (s.error .extraHtml).slash flag with rootAttrs := s.rootAttrs ++ added }
  else {s.slash flag with stage := .beforeHead, rootAttrs := attrs}

def head (s : Leading) (attrs : List Attribute) (flag : Bool) :=
  {s.slash flag with stage := .inHead, headAttrs := attrs}

end Leading

inductive Action where
  | consume (s : Leading)
  | reprocess (s : Leading)
  deriving Repr

/-- Reprocessing within the first three modes is inlined. Only an
implicit head can leave this stage with the same token pending. -/
def initialStep (cfg : Settings) (s : Leading) (t : Token) : Action :=
  if s.stage == .inHead then .reprocess s
  else match t with
  | .comment v => .consume (s.insert (.comment v))
  | .instruction n v => .consume (s.insert (.instruction n v))
  | .doctype d => .consume (s.documentType cfg d)
  | _ =>
    if (match t with | .char c => Syntax.whitespace c | _ => false) then .consume s
    else
      let s := if s.stage == .initial then s.noDoctype cfg else s
      match t with
      | .start "html" attrs flag => .consume (s.html attrs flag)
      | .stop name =>
        if name ∈ ["head", "body", "html", "br"] then .reprocess (s.head [] false)
        else .consume (s.error .unexpectedEnd)
      | .start "head" attrs flag => .consume (s.head attrs flag)
      | _ => .reprocess (s.head [] false)

structure Prefix where
  leading : Leading
  rest : List Token
  deriving Repr, DecidableEq

inductive Enters (cfg : Settings) : Leading → List Token → Prefix → Prop where
  | nil : Enters cfg s [] ⟨s, []⟩
  | stop : initialStep cfg s t = .reprocess next → Enters cfg s (t :: ts) ⟨next, t :: ts⟩
  | consume : initialStep cfg s t = .consume next → Enters cfg next ts p → Enters cfg s (t :: ts) p

theorem Enters.suffix {cfg s ts p} (h : Enters cfg s ts p) : p.rest <:+ ts := by
  induction h with
  | nil | stop => exact List.suffix_refl _
  | consume _ _ ih => exact ih.trans (List.suffix_cons _ _)

theorem Enters.unique {cfg s ts p q} (h : Enters cfg s ts p) (g : Enters cfg s ts q) :
    p = q := by
  induction h generalizing q with
  | nil => cases g; rfl
  | stop eq => cases g <;> grind
  | consume eq _ ih => cases g <;> grind

end Html.Tree
