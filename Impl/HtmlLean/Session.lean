import HtmlLean.Parser
import Html.Parser.Session

namespace HtmlLean
open Html Html.Parser

/-- Consume input up to EOF or the next parser-inserted HTML script.
The caller may modify the suspended tree and prepend more input. -/
def resume (k : Session) : Html.Parser.Event :=
  match _he : k.unread with
  | [] =>
    let lex := Tokenizer.atEOF k.machine.lex
    let next := Parser.deliver (.ready k.machine.tree lex) (lex.tokens.reverse ++ [.eof])
    .finished next.result
  | c :: cs =>
    let s := k.machine
    let m := Tokenizer.step Reference.read s.lex c cs
    let next := Parser.deliver (.ready s.tree (m.advance s.lex.pos)) m.state.tokens.reverse
    let session := Session.mk next (cs.drop m.extra)
    if scriptEnd s m then .script s.tree.top session else resume session
termination_by k.unread.length
decreasing_by simp_all; omega

theorem resume_correct (k : Session) :
    Stops Reference.read k.machine k.unread (resume k) := by
  rw [resume]
  split
  all_goals rename_i h; rw [h]
  · exact .eof rfl (Parser.deliver_correct ..)
  · dsimp only
    split
    · exact .script rfl (Parser.deliver_correct ..) (by assumption)
    · exact .next rfl (Parser.deliver_correct ..) (by simp_all) (resume_correct ⟨_, _⟩)
termination_by k.unread.length
decreasing_by simp_all; omega

theorem resume_iff (k : Session) (ev : Html.Parser.Event) :
    resume k = ev ↔ Stops Reference.read k.machine k.unread ev :=
  ⟨fun eq => eq ▸ resume_correct k, (resume_correct k).unique⟩

end HtmlLean
