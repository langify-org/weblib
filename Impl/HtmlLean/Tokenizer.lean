import Html.Tokenizer
import HtmlLean.Reference

namespace HtmlLean
open Html.Tokenizer

def run (s : State) : List Char → Output
  | [] => finish s
  | c :: cs =>
    let m := step Reference.read s c cs
    run (m.advance s.pos) (cs.drop m.extra)
termination_by cs => cs.length
decreasing_by simp; omega

theorem run_correct (s : State) (cs : List Char) : Runs Reference.read s cs (run s cs) := by
  fun_induction run s cs with
  | case1 => exact .nil
  | case2 => exact .cons rfl (by assumption)

theorem run_iff (s : State) (cs : List Char) (out : Output) :
    run s cs = out ↔ Runs Reference.read s cs out :=
  ⟨fun h => h ▸ run_correct s cs, (run_correct s cs).unique⟩

def tokenize (input : String) (initial : State := {}) : Output :=
  run initial (preprocess input.toList)

end HtmlLean
