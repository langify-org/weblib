import Html.Parser
import HtmlLean.Reference

namespace HtmlLean
open Html Html.Parser
open Html.Tokenizer (Token)

namespace Parser

/-- Finish all reprocessing before asking for a new token. -/
def handle (t : Token) (b : Builder) : Builder :=
  match _h : b.dispatch t with
  | .done s => s.finishToken t
  | .retry s => handle t s
termination_by b.rank
decreasing_by exact (Progress.dispatch_decreases _h).lex

theorem handle_correct (t : Token) (b : Builder) : Handles t b (handle t b) := by
  rw [handle]
  split
  · exact .done (by assumption)
  · exact .retry (by assumption) (handle_correct t _)
termination_by b.rank
decreasing_by exact (Progress.dispatch_decreases (by assumption)).lex

def accept (b : Builder) (t : Token) : Builder :=
  if b.skipLF && t == .char '\n' then b.startToken else handle t b.startToken

theorem accept_iff (b : Builder) (t : Token) (out : Builder) :
    accept b t = out ↔ Accepts b t out := by
  have h : Accepts b t (accept b t) := by
    unfold Accepts accept
    split
    · rfl
    · exact handle_correct ..
  exact ⟨fun eq => eq ▸ h, h.unique⟩

def deliver (s : Machine) : List Token → Machine
  | [] => s
  | t :: ts => deliver (.collect (accept s.tree t) s.lex) ts

theorem deliver_correct (s : Machine) (ts : List Token) :
    Delivers s ts (deliver s ts) := by
  induction ts generalizing s with
  | nil => exact .nil
  | cons t ts ih => exact .cons ((accept_iff ..).mp rfl) (ih _)

theorem deliver_ready (b : Builder) (s : Tokenizer.State) (ts : List Token) :
    Ready (deliver (.ready b s) ts) :=
  (deliver_correct ..).ready (before_delivery ..)

/-- The head dispatcher switches the lexer to RCDATA before it reads
the first character after a title start tag. -/
theorem title_feedback (s : Machine) (attrs : List Attribute)
    (mode : s.tree.mode = .inHead) (ns : s.tree.adjusted.ns = .html) :
    let next := deliver s [.start "title" attrs false]
    next.lex.mode = .text .rcdata ∧ next.tree.mode = .text ∧ next.lex.pos = s.lex.pos := by
  let b := s.tree.startToken
  have html : b.adjusted.ns = .html := ns
  have head : b.mode = .inHead := mode
  have eq : b.dispatch (.start "title" attrs false) =
      .done (b.beginText "title" attrs .rcdata) := by
    simp only [Builder.dispatch, Builder.foreignStep, useHtml, html, beq_self_eq_true,
      Bool.true_or, ↓reduceIte, Builder.htmlStep, head]
    rfl
  have accepted : accept s.tree (.start "title" attrs false) =
      b.beginText "title" attrs .rcdata := by
    apply (accept_iff ..).mpr
    simp only [Accepts, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      show (Token.start "title" attrs false == .char '\n') = false from rfl]
    exact Handles.done eq
  simp only [deliver, accepted]
  exact ⟨rfl, rfl, rfl⟩

def run (s : Machine) : List Char → Result
  | [] =>
    let lex := Tokenizer.atEOF s.lex
    (deliver (.ready s.tree lex) (lex.tokens.reverse ++ [.eof])).result
  | c :: cs =>
    let m := Tokenizer.step Reference.read s.lex c cs
    let next := deliver (.ready s.tree (m.advance s.lex.pos)) m.state.tokens.reverse
    run next (cs.drop m.extra)
termination_by cs => cs.length
decreasing_by simp; omega

theorem run_correct (s : Machine) (cs : List Char) : Runs Reference.read s cs (run s cs) := by
  fun_induction run s cs with
  | case1 => exact .eof rfl (deliver_correct ..)
  | case2 => exact .next rfl (deliver_correct ..) (by assumption)

end Parser

/-- Parse a decoded document, or a fragment when cfg.context is set.
Scripting selects the handling of noscript. Use resume to supply host effects. -/
def parse (input : String) (cfg : Config := {}) : Result :=
  Parser.run (.initial cfg) (Tokenizer.preprocess input.toList)

theorem parse_iff (input : String) (cfg : Config) (out : Result) :
    parse input cfg = out ↔ Parses Reference.read cfg input out := by
  have h : Parses Reference.read cfg input (parse input cfg) := Parser.run_correct ..
  exact ⟨fun eq => eq ▸ h, h.unique⟩

end HtmlLean
