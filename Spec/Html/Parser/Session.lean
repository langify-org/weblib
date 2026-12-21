import Html.Parser

/-! Synchronous insertion points (§§13.2.3, 13.2.6.4.8 and the document
write steps). The host interprets script source. The parser exposes the
unread suffix and accepts effects, without assuming a JavaScript engine,
a network loader, or a browser event loop. -/
namespace Html.Parser

structure Session where
  machine : Machine
  unread : List Char
  deriving Repr

def Session.start (input : String) (cfg : Config) : Session :=
  ⟨.initial cfg, Tokenizer.preprocess input.toList⟩

def Session.write (s : Session) (input : String) : Session :=
  {s with unread := Tokenizer.preprocess input.toList ++ s.unread}

theorem Session.write_suffix (s : Session) (input : String) :
    s.unread <:+ (s.write input).unread :=
  List.suffix_append ..

theorem Session.write_order (s : Session) (a b : String) :
    ((s.write a).write b).unread =
      Tokenizer.preprocess b.toList ++ Tokenizer.preprocess a.toList ++ s.unread := by
  simp [write, List.append_assoc]

/-- Insertions change neither the lexer nor the tree until resumed. -/
theorem Session.write_machine (s : Session) (v : String) :
    (s.write v).machine = s.machine := rfl

def Session.withArena (s : Session) (a : Arena) : Session :=
  {s with machine := {s.machine with tree := {s.machine.tree with arena := a}}}

def Node.replaceAttr (n : Node) (key value : String) : Node :=
  match n.data with
  | .element e =>
    let key := if e.ns == .html then asciiKey key else key
    let attrs := if (e.attr key).isSome then
        e.attrs.map fun a => if a.name == key then {a with value} else a
      else e.attrs ++ [⟨key, value⟩]
    {n with data := .element {e with attrs}, created := some (n.created.getD e)}
  | _ => n

theorem Node.creation_preserved (n : Node) (e : Element) (h : n.data = .element e)
    (k v : String) : (n.replaceAttr k v).created = some (n.created.getD e) := by
  simp [replaceAttr, h]

def Session.setAttr (s : Session) (i : Idx) (key value : String) : Session :=
  s.withArena (Arena.modify s.machine.tree.arena i (·.replaceAttr key value))

def Session.remove (s : Session) (i : Idx) : Session :=
  s.withArena (Arena.detach s.machine.tree.arena i)

def Session.appendRoot (s : Session) (i : Idx) : Option Session := do
  let a := s.machine.tree.arena
  let .element _ := (Arena.get a i).data | none
  let a := Arena.detach a i
  guard (Arena.documentElement a).isNone
  return s.withArena (Arena.attach a {parent := 0} i)

theorem Session.remove_linked (s : Session) (h : Arena.Linked s.machine.tree.arena) (i : Idx) :
    Arena.Linked (s.remove i).machine.tree.arena := h.detach i

theorem Session.setAttr_linked (s : Session) (h : Arena.Linked s.machine.tree.arena) (i : Idx)
    (k v : String) : Arena.Linked (s.setAttr i k v).machine.tree.arena := by
  apply h.modify i (·.replaceAttr k v)
  all_goals intro n; unfold Node.replaceAttr; split <;> rfl

inductive Event where
  | finished (out : Result)
  | script (node : Idx) (continuation : Session)
  deriving Repr

/-- Only parser-inserted HTML script elements in a scripting-enabled
document request a host action here. The host decides whether to execute. -/
def scriptEnd (s : Machine) (m : Tokenizer.Move) : Bool :=
  s.tree.cfg.scripting && s.tree.cfg.context.isNone && s.tree.mode == .text &&
    s.tree.current.is "script" && !s.tree.templateContents && m.state.tokens == [.stop "script"]

/-- Stop at the first script boundary, or at EOF. -/
inductive Stops (read : Tokenizer.Reader) : Machine → List Char → Event → Prop where
  | eof : Tokenizer.atEOF s.lex = lex →
      Delivers (.ready s.tree lex) (lex.tokens.reverse ++ [.eof]) out →
      Stops read s [] (.finished out.result)
  | script : Tokenizer.step read s.lex c cs = m →
      Delivers (.ready s.tree (m.advance s.lex.pos)) m.state.tokens.reverse nextState →
      scriptEnd s m = true →
      Stops read s (c :: cs) (.script s.tree.top ⟨nextState, cs.drop m.extra⟩)
  | next : Tokenizer.step read s.lex c cs = m →
      Delivers (.ready s.tree (m.advance s.lex.pos)) m.state.tokens.reverse nextState →
      scriptEnd s m = false →
      Stops read nextState (cs.drop m.extra) event → Stops read s (c :: cs) event

theorem Stops.unique {read s cs x y} (h : Stops read s cs x) (g : Stops read s cs y) : x = y := by
  induction h generalizing y with
  | eof eq hd =>
    cases g with
    | eof eq' gd => rw [eq] at eq'; cases eq'; rw [hd.unique gd]
  | script eq hd h =>
    cases g with
    | script eq' gd _ => rw [eq] at eq'; cases eq'; rw [hd.unique gd]
    | next => grind
  | next eq hd h _ ih =>
    cases g with
    | script => grind
    | next eq' gd _ rest =>
      rw [eq] at eq'; cases eq'
      rw [← hd.unique gd] at rest
      exact ih rest

theorem Stops.suffix {read s cs i k} (h : Stops read s cs (.script i k)) :
    k.unread <:+ cs ∧ k.unread.length < cs.length := by
  generalize he : Event.script i k = ev at h
  induction h with
  | eof => contradiction
  | script =>
    cases he
    refine ⟨(List.drop_suffix ..).trans (List.suffix_cons ..), ?_⟩
    simp; omega
  | next _ _ _ _ ih =>
    obtain ⟨hs, hl⟩ := ih he
    exact ⟨hs.trans ((List.drop_suffix ..).trans (List.suffix_cons ..)), by simp_all; omega⟩

def Resumes (read : Tokenizer.Reader) (out : Result) : Event → Prop
  | .finished result => result = out
  | .script _ k => Runs read k.machine k.unread out

/-- Without a host mutation, splitting a run at a script preserves
the result of uninterrupted parsing. -/
theorem Stops.resume {read s cs ev out} (h : Stops read s cs ev) (rest : Resumes read out ev) :
    Runs read s cs out := by
  induction h with
  | eof eq del => cases (show _ = _ from rest); exact .eof eq del
  | script eq del _ => exact .next eq del rest
  | next eq del _ _ ih => exact .next eq del (ih rest)

end Html.Parser
