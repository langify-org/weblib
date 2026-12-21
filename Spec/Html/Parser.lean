import Html.Parser.Links
import Html.Parser.Progress
import Html.Parser.Dispatch
import Html.Parser.Forest
import Html.Parser.Selection

/-! Coupled runs of the HTML tokenizer and tree constructor.
One tokenizer transition may emit several characters. A delivery processes
the entire batch in order, without consuming any more input. -/
namespace Html.Parser
open Tokenizer (Token Reader)

structure Machine where
  tree : Builder
  lex : Tokenizer.State
  deriving Repr

structure Result where
  tree : Builder
  diagnostics : List Tokenizer.Diagnostic
  deriving Repr

def Result.dom (r : Result) : Option (List Dom) :=
  r.tree.dom.map (List.map (Selection.finish false))

def Machine.initial (cfg : Config) : Machine :=
  let mode := cfg.context.elim Tokenizer.TextMode.data (fragmentText cfg.scripting)
  let b := Builder.initial cfg
  ⟨b, {mode := .text mode, foreignContent := b.adjusted.ns != .html}⟩

def Machine.collect (tree : Builder) (lex : Tokenizer.State) : Machine :=
  let mode := tree.request.elim lex.mode Tokenizer.Mode.text
  ⟨tree, {lex with mode, tokens := [], foreignContent := tree.adjusted.ns != .html}⟩

def Machine.ready (tree : Builder) (lex : Tokenizer.State) : Machine :=
  ⟨tree, {lex with tokens := [], foreignContent := tree.adjusted.ns != .html}⟩

def Machine.result (s : Machine) : Result := ⟨s.tree, s.lex.errors.reverse⟩

def Ready (s : Machine) : Prop :=
  s.lex.tokens = [] ∧ s.lex.foreignContent = (s.tree.adjusted.ns != .html)

theorem initial_ready (cfg : Config) : Ready (.initial cfg) := ⟨rfl, rfl⟩

theorem before_delivery (b : Builder) (s : Tokenizer.State) : Ready (.ready b s) := ⟨rfl, rfl⟩

theorem collect_ready (b : Builder) (s : Tokenizer.State) : Ready (.collect b s) := ⟨rfl, rfl⟩

theorem collect_switch {b : Builder} {m} (h : b.request = some m) (s : Tokenizer.State) :
    (Machine.collect b s).lex.mode = .text m := by simp [Machine.collect, h]

theorem collect_keep {b : Builder} (h : b.request = none) (s : Tokenizer.State) :
    (Machine.collect b s).lex.mode = s.mode := by simp [Machine.collect, h]

inductive Delivers : Machine → List Token → Machine → Prop where
  | nil : Delivers s [] s
  | cons : Accepts s.tree t b → Delivers (.collect b s.lex) ts out → Delivers s (t :: ts) out

theorem Delivers.unique {s ts x y} (h : Delivers s ts x) (g : Delivers s ts y) : x = y := by
  induction h generalizing y with
  | nil => cases g; rfl
  | cons ha _ ih =>
    cases g with
    | cons hb rest => rw [← ha.unique hb] at rest; exact ih rest

theorem Delivers.ready {s ts out} (h : Delivers s ts out) (hs : Ready s) : Ready out := by
  induction h with
  | nil => exact hs
  | cons _ _ ih => exact ih (collect_ready ..)

theorem Delivers.no_input {s ts out} (h : Delivers s ts out) :
    out.lex.pos = s.lex.pos ∧ out.lex.lastStart = s.lex.lastStart ∧ out.lex.errors = s.lex.errors := by
  induction h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons _ _ ih => exact ih

/-- The suffix is dropped exactly once per tokenizer move, irrespective
of the number of tree retries. EOF is delivered after outstanding text. -/
inductive Runs (read : Reader) : Machine → List Char → Result → Prop where
  | eof : Tokenizer.atEOF s.lex = lex →
      Delivers (.ready s.tree lex) (lex.tokens.reverse ++ [.eof]) out → Runs read s [] out.result
  | next : Tokenizer.step read s.lex c cs = m →
      Delivers (.ready s.tree (m.advance s.lex.pos)) m.state.tokens.reverse nextState →
      Runs read nextState (cs.drop m.extra) out → Runs read s (c :: cs) out

theorem Runs.unique {read s cs x y} (h : Runs read s cs x) (g : Runs read s cs y) : x = y := by
  induction h generalizing y with
  | eof eq hd =>
    cases g with
    | eof eq' gd => rw [eq] at eq'; cases eq'; rw [hd.unique gd]
  | next eq hd _ ih =>
    cases g with
    | next eq' gd rest =>
      rw [eq] at eq'; cases eq'
      rw [← hd.unique gd] at rest
      exact ih rest

def Parses (read : Reader) (cfg : Config) (input : String) (result : Result) :=
  Runs read (.initial cfg) (Tokenizer.preprocess input.toList) result

end Html.Parser
