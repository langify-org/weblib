import Html.Parser.Model

/-! Immutable projection of the document. A template's children here
are its content fragment, distinct from its ordinary child list. -/
namespace Html.Parser

inductive Dom where
  | element (e : Element) (children : List Dom)
  | template (attrs : List Attribute) (content : List Dom)
  | text (s : String)
  | misc (n : Tree.Node)
  deriving Repr, Inhabited

/-- Follow child links, checking parent links at each edge. A finite tree
of N allocated nodes cannot have more than N elements on any path. -/
def forest (a : Arena) (parent : Idx) : Nat → Option (List Dom)
  | 0 => none
  | depth + 1 => do
    let p ← a[parent]?
    p.children.toList.mapM fun i => do
      let n ← a[i]?
      guard (n.parent == some parent)
      match n.data with
      | .text v => return .text v
      | .misc v => return .misc v
      | .element e =>
        if e.is "template" then
          let j ← n.content
          let content ← a[j]?
          guard (content.data == .fragment && n.children.isEmpty)
          return .template e.attrs (← forest a j depth)
        else return .element e (← forest a i depth)
      | _ => none

def Builder.dom (b : Builder) : Option (List Dom) :=
  forest b.arena (if b.cfg.context.isSome then 1 else 0) b.arena.size

end Html.Parser
