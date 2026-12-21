import Html.Parser.Model

/-! HTML §§13.2.4.1–3, 13.2.6.3. Scope searches test the target
before a barrier, including when the target itself is a barrier. -/
namespace Html.Parser

inductive Scope where
  | ordinary | button | listItem | table
  deriving Repr, DecidableEq

def Scope.barrier (scope : Scope) (e : Element) : Bool :=
  if scope == .table then e.among ["html", "table", "template"]
  else e.boundary || e.among ["applet", "caption", "html", "table", "td", "th", "marquee",
         "object", "select", "template"] ||
    (scope == .listItem && e.among ["ol", "ul"]) || (scope == .button && e.is "button")

def reaches (target barrier : Idx → Bool) : List Idx → Bool
  | [] => false
  | i :: is => target i || (!barrier i && reaches target barrier is)

def InScope (target barrier : Idx → Bool) (stack : List Idx) : Prop :=
  ∃ above i below, stack = above ++ i :: below ∧ target i ∧ ∀ j ∈ above, barrier j = false

theorem reaches_iff (target barrier : Idx → Bool) (stack : List Idx) :
    reaches target barrier stack = true ↔ InScope target barrier stack := by
  induction stack with
  | nil => simp [reaches, InScope]
  | cons i is ih =>
    rw [reaches, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', ih]
    constructor
    · rintro (yes | ⟨pass, above, k, below, eq, hk, all⟩)
      · exact ⟨[], i, is, rfl, yes, by simp⟩
      · exact ⟨i :: above, k, below, by simp [eq], hk, by simpa [pass] using all⟩
    · rintro ⟨above, k, below, eq, hk, all⟩
      cases above with
      | nil => exact .inl ((List.cons.inj eq).1.symm ▸ hk)
      | cons j js =>
        obtain ⟨rfl, he⟩ := List.cons.inj eq
        exact .inr ⟨all _ (by simp), js, k, below, he, hk, fun x hx => all x (by simp [hx])⟩

namespace Builder

def sees (b : Builder) (target : Idx → Bool) (scope := Scope.ordinary) : Bool :=
  reaches target (fun i => scope.barrier (b.el i)) b.stack

def inScope (b : Builder) (name : String) (scope := Scope.ordinary) : Bool :=
  b.sees (fun i => (b.el i).is name) scope

def through (b : Builder) (test : Idx → Bool) :=
  {b with stack := (b.stack.dropWhile (fun i => !test i)).drop 1}

def close (b : Builder) (name : String) := b.through (fun i => (b.el i).is name)

def untilName (b : Builder) (names : List String) :=
  {b with stack := b.stack.dropWhile (fun i => !(b.el i).among names)}

def implied (b : Builder) (rule := Tree.Implied.normal none) : Builder :=
  {b with stack := b.stack.dropWhile fun i =>
    let e := b.el i
    rule.pops (if e.ns == .html then .html e.name else .foreign)}

def closeP (b : Builder) : Builder :=
  let t := b.implied (.normal (some "p"))
  (if t.current.is "p" then t else t.err).close "p"

def closeIfP (b : Builder) := if b.inScope "p" .button then b.closeP else b

def mark (b : Builder) := {b with active := none :: b.active}

def clear (b : Builder) :=
  {b with active := (b.active.dropWhile Option.isSome).drop 1}

def resetMode (b : Builder) : List Idx → Mode
  | [] => .inBody
  | i :: rest =>
    let e := if rest.isEmpty then b.cfg.context.getD (b.el i) else b.el i
    if e.among ["td", "th"] && !rest.isEmpty then .cell
    else if e.is "tr" then .row
    else if e.among ["tbody", "thead", "tfoot"] then .tableBody
    else if e.is "caption" then .caption
    else if e.is "colgroup" then .colgroup
    else if e.is "table" then .inTable
    else if e.is "template" then b.templates.headD .inTemplate
    else if e.is "head" && !rest.isEmpty then .inHead
    else if e.is "body" then .inBody
    else if e.is "frameset" then .frameset
    else if e.is "html" then if b.head.isSome then .afterHead else .leading
    else b.resetMode rest

def reset (b : Builder) := b.go (b.resetMode b.stack).stable

def closeTemplate (b : Builder) (eof := false) : Builder :=
  let t := if eof then b.err "unclosed template" else b.implied .thorough
  let t := if eof || t.current.is "template" then t else t.err
  { (t.close "template").clear with templates := t.templates.drop 1 }.reset

def inBodyEnd (b : Builder) (name : String) : Builder :=
  let found := b.stack.find? fun i => (b.el i).is name || (b.el i).special
  match found with
  | none => b.err
  | some i =>
    if !(b.el i).is name then b.err
    else
      let t := b.implied (.normal (some name))
      (if t.top == i then t else t.err).through (· == i)

/-- Projection of the first three modes into the arena. -/
def beginHead (b : Builder) (l : Tree.Leading) : Builder :=
  let t := {b with leading := l, docMode := l.mode}
  let t := l.beforeRoot.foldl (fun s n => s.misc n (some 0)) t
  let t := if t.cfg.context.isSome then t else t.insert "html" l.rootAttrs
  let t := l.beforeHead.foldl (fun s n => s.misc n) t
  let t := t.insert "head" l.headAttrs
  {t with head := some t.top, mode := .inHead}

end Builder
end Html.Parser
