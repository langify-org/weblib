import Html.Syntax.Attribute

/-! HTML §13.1.2.4. The context refers to the intended tree, before
omission. Names are HTML local names in lowercase. The caller determines
namespaces, custom element status and the immediate neighbors. -/
namespace Html.Syntax

inductive Neighbor where
  | boundary
  | comment
  | space
  | html (name : String)
  | foreign
  | other
  deriving DecidableEq, Repr

inductive Parent where
  | html (name : String)
  | autonomousCustom
  | other
  deriving DecidableEq, Repr

def Neighbor.oneOf (n : Neighbor) (names : List String) : Bool :=
  match n with
  | .html name => name ∈ names
  | _ => false

def Neighbor.spaceOrComment (n : Neighbor) : Bool := n == .space || n == .comment

/-- Previous is present exactly for an immediately preceding HTML element
whose end tag was omitted. Boundary as first child means the element is empty. -/
def omitStart (name : String) (attrs : List Attribute) (first : Neighbor)
    (previous : Option String) : Bool :=
  attrs.isEmpty && match name with
  | "html" => first != .comment
  | "head" => match first with
    | .boundary | .html _ | .foreign => true
    | _ => false
  | "body" => !first.spaceOrComment &&
      !first.oneOf ["meta", "noscript", "link", "script", "style", "template"]
  | "colgroup" => first == .html "col" && previous != some "colgroup"
  | "tbody" => first == .html "tr" &&
      !(previous.any fun p => p ∈ ["tbody", "thead", "tfoot"])
  | _ => false

def Parent.allowsFinalP : Parent → Bool
  | .html n => !(n ∈ ["a", "audio", "del", "ins", "map", "noscript", "video"])
  | _ => false

/-- Boundary as next sibling means no more content in the parent. -/
def omitEnd (name : String) (next : Neighbor) (parent : Parent) : Bool :=
  let last := next == .boundary
  match name with
  | "html" | "body" => next != .comment
  | "head" | "colgroup" | "caption" => !next.spaceOrComment
  | "li" | "tr" => next == .html name || last
  | "dt" => next.oneOf ["dt", "dd"]
  | "dd" => next.oneOf ["dd", "dt"] || last
  | "p" => next.oneOf [
      "address", "article", "aside", "blockquote", "details", "dialog", "div", "dl",
      "fieldset", "figcaption", "figure", "footer", "form", "h1", "h2", "h3", "h4",
      "h5", "h6", "header", "hgroup", "hr", "main", "menu", "nav", "ol", "p",
      "pre", "search", "section", "table", "ul"] || (last && parent.allowsFinalP)
  | "rt" | "rp" => next.oneOf ["rt", "rp"] || last
  | "optgroup" => next.oneOf ["optgroup", "hr"] || last
  | "option" => next.oneOf ["option", "optgroup", "hr"] || last
  | "thead" => next.oneOf ["tbody", "tfoot"]
  | "tbody" => next.oneOf ["tbody", "tfoot"] || last
  | "tfoot" => last
  | "td" | "th" => next.oneOf ["td", "th"] || last
  | _ => false

theorem omitStart_empty {name attrs first previous}
    (h : omitStart name attrs first previous = true) : attrs = [] := by
  unfold omitStart at h
  exact List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp h).1

theorem omit_tbody (attrs : List Attribute) (first : Neighbor) (prev : Option String) :
    omitStart "tbody" attrs first prev = true ↔
      attrs = [] ∧ first = .html "tr" ∧ ∀ p, prev = some p → p ∉ ["tbody", "thead", "tfoot"] := by
  cases prev <;> simp [omitStart]

theorem omit_last_p (parent : Parent) :
    omitEnd "p" .boundary parent = true ↔
      ∃ n, parent = .html n ∧ n ∉ ["a", "audio", "del", "ins", "map", "noscript", "video"] := by
  cases parent <;> simp [omitEnd, Neighbor.oneOf, Parent.allowsFinalP]

end Html.Syntax
