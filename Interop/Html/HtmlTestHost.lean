import HtmlLean.Session

/-! Test host for the synchronous scripted WPT files. Interpret a small
closed grammar of DOM operations on the live session. No JavaScript runtime,
network access, fixture identifiers or expected outputs are involved.
Unsupported operations fail the comparison. -/
namespace TestHost
open Html.Parser

private inductive Part where
  | word (s : String)
  | literal (s : String)
  deriving DecidableEq

open Part

private def lex (source : String) : Option (List (List Part)) := do
  let mut rows := #[]
  let mut row := #[]
  let mut buf := ""
  let mut quote := none
  for c in source.toList ++ [';'] do
    if let some q := quote then
      if c == q then
        row := row.push (.literal buf)
        buf := ""
        quote := none
      else
        guard (c != '\\')
        buf := buf.push c
    else if c.isAlphanum || c == '_' then buf := buf.push c
    else
      if !buf.isEmpty then
        row := row.push (.word buf)
        buf := ""
      if Html.Syntax.whitespace c then continue
      if c == ';' then
        if !row.isEmpty then rows := rows.push row.toList
        row := #[]
      else if c == '"' || c == '\'' then quote := some c
      else row := row.push (.word (String.singleton c))
  guard quote.isNone
  return rows.toList

private def descendants (a : Arena) (i : Idx) : Nat → List Idx
  | 0 => []
  | n+1 => (Arena.get a i).children.toList.flatMap fun j => j :: descendants a j n

private def lookup (a : Arena) (env : List (String × Idx)) :
    List Part → Option (Idx × List Part)
  | word "document" :: word "." :: word "documentElement" :: tail => do
    return (← Arena.documentElement a, tail)
  | word "document" :: word "." :: word op :: word "(" :: literal v :: word ")" :: tail => do
    let nodes := (descendants a 0 a.size).filter fun i =>
      match (Arena.get a i).data with
      | .element e => if op == "getElementById" then e.attr "id" == some v else e.name == v
      | _ => false
    if op == "getElementsByTagName" then
      let word "[" :: word index :: word "]" :: more := tail | none
      let idx ← index.toNat?
      return (← nodes[idx]?, more)
    guard (op ∈ ["getElementById", "querySelector"])
    return (← nodes.head?, tail)
  | word name :: tail => do return (← env.lookup name, tail)
  | _ => none

private def concat : List Part → Option String
  | [literal v, word ")"] => some v
  | literal v :: word "+" :: rest => (concat rest).map (v ++ ·)
  | _ => none

private def respond (s : Session) (node : Idx) : Option Session := do
  let a := s.machine.tree.arena
  let mut source := ""
  for i in (Arena.get a node).children do
    let .text t := (Arena.get a i).data | none
    source := source ++ t
  let rows ← lex source
  let mut env := []
  let mut session := s
  for row in rows do
    let a := session.machine.tree.arena
    match row with
    | word "document" :: word "." :: word "write" :: word "(" :: rest =>
      -- A single synchronous write may itself contain further scripts.
      guard (rows.length == 1)
      session := session.write (← concat rest)
    | word "var" :: word name :: word "=" :: rhs =>
      let (i, []) ← lookup a env rhs | none
      env := (name, i) :: env
    | word "document" :: word "." :: word "appendChild" :: word "(" :: rest =>
      let (i, [word ")"]) ← lookup a env rest | none
      session ← session.appendRoot i
    | _ =>
      let (i, method) ← lookup a env row
      match method with
      | [word ".", word "remove", word "(", word ")"] => session := session.remove i
      | [word ".", word "id", word "=", literal v] => session := session.setAttr i "id" v
      | [word ".", word "setAttribute", word "(", literal k, word ",", literal v, word ")"] =>
        session := session.setAttr i k v
      | _ => none
  return session

private def loop (s : Session) : Nat → Option Result
  | 0 => none
  | budget + 1 => do
    match HtmlLean.resume s with
    | .finished r => return r
    | .script node k => loop (← respond k node) budget

def parse (s : String) (cfg : Config) := loop (.start s cfg) (s.length + 1)

end TestHost
