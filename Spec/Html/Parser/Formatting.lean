import Html.Parser.Stack

/-! HTML §§13.2.4.3, 13.2.6.4.7. Active formatting elements and
adoption agency for an unmutated document without a sanitizer. -/
namespace Html.Parser

def formattingNames := ["a", "b", "big", "code", "em", "font", "i", "nobr",
    "s", "small", "strike", "strong", "tt", "u"]

def Element.equivalent (e f : Element) : Bool :=
  e.ns == f.ns && e.name == f.name && e.attrs.length == f.attrs.length &&
  e.attrs.all (fun a => f.attrs.contains a)

namespace Builder

def entries (b : Builder) := (b.active.takeWhile Option.isSome).filterMap id

def formatting (b : Builder) (name : String) := b.entries.find? fun i => (b.el i).is name

def remember (b : Builder) :=
  let same := b.entries.filter fun i => b.current.equivalent (Arena.original b.arena i)
  let active := if same.length < 3 then b.active else b.active.erase same.getLast?
  {b with active := some b.top :: active}

def reconstruct (b : Builder) : Builder :=
  let missing := b.entries.takeWhile fun i => !(b.stack.contains i)
  missing.reverse.foldl (fun t i =>
    let u := t.push (Arena.original t.arena i)
    {u with active := u.active.replace (some i) (some u.top)}) b

def move (b : Builder) (i : Idx) (loc : Place) : Builder :=
  {b with arena := Arena.attach (Arena.detach b.arena i) loc i}

private def copyElement (b : Builder) (i : Idx) : Builder :=
  {b with arena := b.arena.push {data := .element (Arena.original b.arena i)}}

private structure Chain where
  tree : Builder
  last : Idx
  bookmark : Option Idx := none
  count : Nat := 0

/-- Walk from the furthest block towards the subject. The first retained
formatting node fixes the new bookmark position. -/
private def link (c : Chain) (i : Idx) : Chain :=
  let b := c.tree
  let b := if c.count ≥ 3 then {b with active := b.active.erase (some i)} else b
  if !b.active.contains (some i) then
    {c with tree := {b with stack := b.stack.erase i}, count := c.count + 1}
  else
    let fresh := b.arena.size
    let t := b.copyElement i
    let t := {t with stack := t.stack.replace i fresh, active := t.active.replace (some i) (some fresh)}
    {tree := t.move c.last {parent := fresh}, count := c.count + 1,
     last := fresh, bookmark := c.bookmark.or (some fresh)}

private def adoptBlock (b : Builder) (subject block ancestor : Idx) : Builder :=
  let between := ((b.stack.dropWhile (· != block)).drop 1).takeWhile (· != subject)
  let c := between.foldl link {tree := b, last := block}
  let b := c.tree.move c.last (c.tree.place (some ancestor))
  let fresh := b.arena.size
  let children := (Arena.get b.arena block).children
  let b := b.copyElement subject
  let b := children.foldl (fun t i => t.move i {parent := fresh}) b
  let b := b.move fresh {parent := block}
  let stack := b.stack.erase subject
  let active := match c.bookmark with
    | none => b.active.replace (some subject) (some fresh)
    | some i =>
      let xs := b.active.erase (some subject)
      xs.insertIdx (xs.idxOf (some i)) (some fresh)
  {b with active, stack := stack.insertIdx (stack.idxOf block) fresh}

/-- Eight is the outer-loop limit specified by the algorithm. -/
private def adoptionLoop (name : String) (b : Builder) : Nat → Builder
  | 0 => b
  | n+1 =>
    match b.formatting name with
    | none => b.inBodyEnd name
    | some f =>
      if !b.stack.contains f then {b.err with active := b.active.erase (some f)}
      else if !b.sees (· == f) then b.err
      else
        let b := if f == b.top then b else b.err
        let above := (b.stack.takeWhile (· != f)).reverse
        match above.find? (fun i => (b.el i).special) with
        | none => {b.through (· == f) with active := b.active.erase (some f)}
        | some block =>
          let parent := ((b.stack.dropWhile (· != f)).drop 1).headD 0
          adoptionLoop name (b.adoptBlock f block parent) n

def adopt (b : Builder) (name : String) : Builder :=
  if b.current.is name && !b.active.contains (some b.top) then b.pop
  else adoptionLoop name b 8

def startFormatting (b : Builder) (name : String) (attrs : List Attribute) : Builder :=
  let b := if name == "a" then
      match b.formatting "a" with
      | none => b
      | some i =>
        let t := b.err.adopt "a"
        {t with stack := t.stack.erase i, active := t.active.erase (some i)}
    else b
  let b := b.reconstruct
  let b := if name == "nobr" && b.inScope "nobr" then (b.err.adopt name).reconstruct else b
  (b.insert name attrs).remember

end Builder
end Html.Parser
